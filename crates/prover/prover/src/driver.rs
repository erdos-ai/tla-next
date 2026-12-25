use std::collections::HashMap;
use std::rc::Rc;

use prove_decide::Verdict;
use prove_obligations::errors::{ObligationError, Result};
use prove_obligations::expression::{
    Builtin, Channel, Expr, ExprCore, HypNode, IdentityCache, ObligationWarning, Sequent, expr,
    get_children, get_hyp_expression,
};
use prove_obligations::index::PrintedObligation;
use prove_obligations::prep::fingerprint::get_fingerprint;
use prove_obligations::prep::methods::{FoundMethods, Method, find_methods_with_defaults};
use prove_obligations::prep::normalize::{
    expand_defs, is_trivial, normalize_expand, normalize_sequent,
};
use prove_obligations::proof::ObligationKind;
use prove_obligations::ship::{DEFAULT_SMT_LOGIC, ProofAttempt, encode_normalized, is_smt_lib};
use prove_obligations::smt::rewrite::EncodingSession;

use crate::tlapm_cache::{KnownAttempt, KnownAttempts, KnownResults};

#[derive(Clone, Debug, PartialEq)]
pub struct Request {
    pub key: String,
    pub prover: String,
    pub text: String,
    /// Includes the scheduler's initial wait, even for a shorter method timeout.
    pub time_limit_ms: f64,
    pub method_time_limit_ms: f64,
    /// The obligation's position in the run, by which the TypeScript's pool decides the earliest
    /// first.
    pub priority: usize,
}

/// How the caller answered a request: the backend's verdict; the message of the failure that
/// kept the backend from running, which tlapm reports as the attempt's reason (`Method.NotTried`,
/// a `Cantwork`); or that of a `TlaUnsupportedError`.
#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    Decided {
        verdict: Verdict,
        starts_with_verdict: bool,
        time_used_ms: f64,
    },
    Failed(String),
    /// The message of a `TlaUnsupportedError`: the backend couldn't take the text, which the
    /// TypeScript counts as not tried.
    Unsupported(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Status {
    Proved { prover: String },
    Trivial,
    Failed { reason: String },
    Unsupported { reason: String },
}

#[derive(Clone, Debug)]
pub struct Attempt {
    pub attempt: ProofAttempt,
    /// Why the method didn't prove the obligation, as tlapm's `reason` names it: `false`,
    /// `timeout`, or the message of a failure that kept the backend from running (`Cantwork`).
    pub reason: Option<String>,
    pub verdict: Option<Verdict>,
    /// tlapm quotes a failed SMT verdict only if it begins the solver output.
    pub starts_with_verdict: bool,
    pub solver_output: Option<String>,
    pub time_used_ms: Option<f64>,
    /// Whether TLA Next couldn't try the method where tlapm does: it has no backend for it, or
    /// can't encode the obligation for it.
    pub is_skipped: bool,
}

#[derive(Clone, Debug)]
pub struct Report {
    pub id: usize,
    pub location: String,
    pub text: String,
    pub status: Status,
    pub attempts: Vec<Attempt>,
}

/// A round's result: the reports of the obligations settled before the first that waits, in
/// order, and the decisions the waiting ones need. The run is done when nothing is requested.
#[derive(Debug, Default)]
pub struct Round {
    pub reports: Vec<Report>,
    pub requests: Vec<Request>,
    /// An error that is neither unsupported nor a prover's, which ends the run as
    /// `proveObligations` rethrows it, once the obligations before it are reported.
    pub error: Option<ObligationError>,
    /// What each prover concluded for each fingerprint: what the run started from, with what it
    /// concluded since, which the fingerprints file saves once the run is done.
    pub results: KnownResults,
}

/// What `proveObligations` takes of tlapm's command line: the results it starts from (the
/// fingerprints file), whether an obligation may reuse a result (`--nofp` and `--nofpl` forget
/// them), and whether it proves at all (`--noproving` only reuses).
pub struct Settings {
    pub known: KnownResults,
    pub is_fingerprinted: Box<dyn Fn(&PrintedObligation) -> bool>,
    pub is_proving: bool,
    pub smt_logic: String,
    pub wait_ms: f64,
    pub default_methods: Option<Vec<Method>>,
    pub stretch: f64,
    pub flatten_obligations: bool,
}

impl Default for Settings {
    fn default() -> Self {
        Settings {
            known: KnownResults::default(),
            is_fingerprinted: Box::new(|_| true),
            is_proving: true,
            smt_logic: DEFAULT_SMT_LOGIC.to_owned(),
            wait_ms: 3000.0,
            default_methods: None,
            stretch: 1.0,
            flatten_obligations: true,
        }
    }
}

#[derive(Debug)]
struct MethodFailure {
    reason: String,
    is_decided: bool,
}

const ENCODED: [&str; 9] = [
    "smt", "z3", "cvc3", "yices", "verit", "zenon", "isabelle", "ls4", "spass",
];

/// What tlapm warns, on stderr and before the obligation in its toolbox message, where a method
/// is Cooper's.
pub const COOPER_WARNING: &str = "Cooper's method is not available any more.";

// The frontends and Prep.flatten add no CASE without OTHER, so the SMT encoder standardizes one
// only in an obligation that has one after Prep.normalize_expand.
fn has_incomplete_case(expression: &Expr) -> bool {
    matches!(expression.core, ExprCore::Case { other: None, .. })
        || get_children(expression)
            .into_iter()
            .any(has_incomplete_case)
}

fn get_budget(method: &Method) -> f64 {
    method
        .rlimit
        .map_or(method.time_limit_ms / 1000.0, |rlimit| rlimit as f64)
}

fn get_digest(text: &str) -> String {
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    });
    format!("{hash:016x}")
}

/// What the rounds of one run work out the same way each time, by obligation index: its methods and
/// fingerprint, its sequent after Prep.normalize_expand, and each text a backend receives, by the
/// method and the CASE count it starts from. A round starts again from the beginning, and with it
/// costs the driver's bookkeeping and not Prep's. A caller keeps one per run, and a new run starts
/// with a new one.
#[derive(Default)]
pub struct Cache {
    heads: HashMap<usize, (FoundMethods, String)>,
    sequents: HashMap<usize, Rc<Sequent>>,
    refusals: HashMap<usize, String>,
    notes: HashMap<usize, Vec<ObligationWarning>>,
    numberings: HashMap<usize, bool>,
    /// Whether a hypothesis, which the obligations of a module share, has a CASE without OTHER.
    incomplete_hyps: IdentityCache<HypNode, bool>,
    texts: HashMap<(usize, usize, usize), (Result<String>, EncodingSession)>,
}

// The frontends in the order Prep.normalize_expand names the one whose soundness check failed.
const FAILING_FRONTENDS: [&str; 5] = [
    "expandenabled",
    "expandcdot",
    "lambdify",
    "enabledaxioms",
    "levelcomparison",
];

struct Run<'a> {
    obligations: &'a [PrintedObligation],
    answers: &'a dyn Fn(&str) -> Option<Answer>,
    cache: &'a mut Cache,
    settings: &'a Settings,
    results: KnownResults,
    case_errors: usize,
    warnings: Vec<ObligationWarning>,
    is_waiting: bool,
    is_count_open: bool,
    waiting_fingerprints: Vec<String>,
    texts: HashMap<String, String>,
    requests: Vec<Request>,
    is_merged: bool,
}

enum Proving {
    Settled(Report),
    Waiting,
}

/// An obligation as Prep.ship tries it: a thunk for each of its methods, each evaluated in turn,
/// where Prep.already_processed reads what the results hold then, until one proves it.
#[derive(Debug)]
pub struct Task {
    pub position: usize,
    is_started: bool,
    next: usize,
    pending: Option<usize>,
    attempts: Vec<Attempt>,
    failures: Vec<MethodFailure>,
}

impl Task {
    pub fn new(position: usize) -> Task {
        Task {
            position,
            is_started: false,
            next: 0,
            pending: None,
            attempts: Vec::new(),
            failures: Vec::new(),
        }
    }

    pub fn attempts(&self) -> &[Attempt] {
        &self.attempts
    }
}

/// Where a task's thunks came to: it is settled, it needs a decision, or, in a round, it waits for
/// an earlier obligation's CASE count.
pub enum Step<Wait = std::convert::Infallible> {
    Settled(Report),
    Decide(Request),
    Blocked(Wait),
}

impl Run<'_> {
    fn get_head(&mut self, position: usize) -> Result<(FoundMethods, String)> {
        if let Some(head) = self.cache.heads.get(&position) {
            return Ok(head.clone());
        }
        let obligation = &self.obligations[position];
        let mut methods = find_methods_with_defaults(
            &obligation.sequent,
            obligation.method.as_ref(),
            self.settings.default_methods.as_deref(),
        )?;
        if self.settings.stretch != 1.0 {
            for method in &mut methods.provers {
                if !matches!(method.prover.as_str(), "cooper" | "fail" | "trivial") {
                    method.time_limit_ms =
                        (method.time_limit_ms / 1000.0 * self.settings.stretch) * 1000.0;
                }
            }
        }
        let head = (methods, get_fingerprint(&obligation.sequent)?);
        self.cache.heads.insert(position, head.clone());
        Ok(head)
    }

    fn get_prepared(
        &mut self,
        position: usize,
        methods: &FoundMethods,
        is_reached: bool,
    ) -> Result<Rc<Sequent>> {
        if is_reached && let Some(notes) = self.cache.notes.remove(&position) {
            self.warnings.extend(notes);
        }
        if let Some(prepared) = self.cache.sequents.get(&position) {
            return Ok(prepared.clone());
        }
        if let Some(message) = self.cache.refusals.get(&position) {
            return Err(ObligationError::Prover(message.clone()));
        }
        let obligation = &self.obligations[position];
        let mut notes = Vec::new();
        let sequent = normalize_expand(
            &obligation.sequent,
            obligation.method.as_ref(),
            Some(methods),
            obligation.is_enabled_axioms_sound,
            obligation.locus.as_ref(),
            &mut |warning| notes.push(warning),
        );
        if is_reached {
            self.warnings.extend(notes);
        } else if !notes.is_empty() {
            self.cache.notes.insert(position, notes);
        }
        let sequent = match sequent {
            Err(ObligationError::Prover(message)) => {
                self.cache.refusals.insert(position, message.clone());
                return Err(ObligationError::Prover(message));
            }
            sequent => sequent?,
        };
        let prepared = Rc::new(sequent);
        self.cache.sequents.insert(position, prepared.clone());
        Ok(prepared)
    }

    // Whether the SMT encoder numbers a CASE of the prepared obligation.
    fn has_numbered_case(&mut self, position: usize, sequent: &Sequent) -> bool {
        if let Some(is_numbering) = self.cache.numberings.get(&position) {
            return *is_numbering;
        }
        let hyps = &mut self.cache.incomplete_hyps;
        let is_numbering = sequent.context.iter().any(|hyp| {
            hyps.get(hyp).unwrap_or_else(|| {
                let is_incomplete = get_hyp_expression(hyp).is_some_and(has_incomplete_case);
                hyps.insert(hyp, is_incomplete);
                is_incomplete
            })
        }) || has_incomplete_case(&sequent.active);
        self.cache.numberings.insert(position, is_numbering);
        is_numbering
    }

    // Prep.normalize_expand's failure: the first frontend cited in its order is named, its refusal
    // printed and saved (NotTried, a Cantwork failure), and Prep.ship goes on with the obligation
    // the frontends left, whose goal is FALSE: trivial for a support obligation, else each prover
    // answers from the fingerprints file alone, as no backend runs.
    fn refuse<Wait>(
        &mut self,
        task: &mut Task,
        methods: &FoundMethods,
        fingerprint: &str,
        message: String,
    ) -> Result<Step<Wait>> {
        let position = task.position;
        let Some(prover) = FAILING_FRONTENDS
            .iter()
            .find(|name| methods.frontends.iter().any(|frontend| frontend == *name))
        else {
            return Err(ObligationError::Prover(message));
        };
        let refusal = Attempt {
            attempt: ProofAttempt {
                method: Method {
                    prover: (*prover).to_owned(),
                    time_limit_ms: f64::INFINITY,
                    rlimit: None,
                    tactic: None,
                },
                is_proved: false,
                is_reused: false,
            },
            reason: Some(message.clone()),
            verdict: None,
            starts_with_verdict: false,
            solver_output: None,
            time_used_ms: None,
            is_skipped: false,
        };
        self.save(fingerprint.to_owned(), refusal.clone());
        task.attempts.push(refusal);
        task.failures.push(MethodFailure {
            reason: format!("{prover} failed: {message}"),
            is_decided: true,
        });
        let obligation = &self.obligations[position];
        let falsified = Sequent {
            active: expr(ExprCore::Internal {
                builtin: Builtin::FALSE,
            }),
            ..normalize_sequent(&expand_defs(&obligation.sequent, true)?)?
        };
        if matches!(obligation.kind, ObligationKind::Support) && is_trivial(&falsified)? {
            self.results
                .results
                .get_or_insert_with(fingerprint.to_owned(), KnownAttempts::default);
            let attempts = std::mem::take(&mut task.attempts);
            return Ok(Step::Settled(self.get_base(
                position,
                Status::Trivial,
                attempts,
            )));
        }
        for method in &methods.provers {
            let prior = self.get_prior(position, fingerprint, method);
            if let Some(prior) = prior.clone().filter(|prior| prior.attempt.is_proved) {
                task.attempts.push(Attempt {
                    attempt: ProofAttempt {
                        is_reused: true,
                        ..prior.attempt
                    },
                    time_used_ms: None,
                    ..prior
                });
                return Ok(Step::Settled(self.settle_proved(task, &method.prover)));
            }
            if let Some(prior) =
                prior.filter(|prior| get_budget(&prior.attempt.method) >= get_budget(method))
            {
                task.attempts.push(Attempt {
                    attempt: ProofAttempt {
                        is_reused: true,
                        ..prior.attempt
                    },
                    time_used_ms: None,
                    ..prior
                });
                task.failures.push(MethodFailure {
                    reason: format!(
                        "{} failed on an obligation with the same fingerprint",
                        method.prover
                    ),
                    is_decided: true,
                });
            }
        }
        let reason = task
            .failures
            .iter()
            .map(|failure| failure.reason.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let attempts = std::mem::take(&mut task.attempts);
        Ok(Step::Settled(self.get_base(
            position,
            Status::Failed { reason },
            attempts,
        )))
    }

    fn get_request(
        &mut self,
        position: usize,
        method_index: usize,
        method: &Method,
        text: String,
    ) -> Result<Request> {
        let prover = &method.prover;
        let time_limit_ms = method.time_limit_ms.max(self.settings.wait_ms);
        let key = format!(
            "{position}/{method_index}/{prover}/{time_limit_ms}/{}",
            get_digest(&text)
        );
        match self.texts.get(&key) {
            Some(known) if *known != text => return Err(ObligationError::assert_failure()),
            Some(_) => {}
            None => {
                self.texts.insert(key.clone(), text.clone());
            }
        }
        Ok(Request {
            key,
            prover: prover.clone(),
            text,
            time_limit_ms,
            method_time_limit_ms: method.time_limit_ms,
            priority: position,
        })
    }

    fn get_base(&self, position: usize, status: Status, attempts: Vec<Attempt>) -> Report {
        let obligation = &self.obligations[position];
        Report {
            id: obligation.id,
            location: obligation.location.clone(),
            text: obligation.text.clone(),
            status,
            attempts,
        }
    }

    // Prep.already_processed, which forgets the fingerprint's results on each call under --nofp,
    // and keeps a result of the method's prover with its tactic.
    fn get_prior(
        &mut self,
        position: usize,
        fingerprint: &str,
        method: &Method,
    ) -> Option<Attempt> {
        if !(self.settings.is_fingerprinted)(&self.obligations[position]) {
            self.results.results.remove(fingerprint);
        }
        self.results
            .results
            .get(fingerprint)
            .and_then(|known| known.attempts.get(&method.prover))
            .map(|known| &known.attempt)
            .filter(|prior| prior.attempt.method.tactic == method.tactic)
            .cloned()
    }

    fn settle_proved(&self, task: &mut Task, prover: &str) -> Report {
        let attempts = std::mem::take(&mut task.attempts);
        self.get_base(
            task.position,
            Status::Proved {
                prover: prover.to_owned(),
            },
            attempts,
        )
    }

    // Prep.ship: the provers the step cites, or tlapm's default ones when it cites none, each tried
    // in turn until one proves the obligation. Prep.already_processed reuses what a prover concluded
    // for an obligation with the same fingerprint: a proof, or a failure within at least as much
    // time. Unless the first prover's proof is reused, a trivial obligation needs no prover. Each
    // thunk evaluated here reads the results as they are now; a decision ends the step, and the
    // next step evaluates the thunk after it. In a round, an obligation whose SMT
    // encoding numbers a CASE waits while an earlier obligation may still number one.
    fn step<Wait>(
        &mut self,
        task: &mut Task,
        round_wait: Option<Wait>,
        dispatch: &mut dyn FnMut(usize, &Method) -> Option<String>,
    ) -> Result<Step<Wait>> {
        let position = task.position;
        if let ObligationKind::Error(message) = &self.obligations[position].kind {
            return Ok(Step::Settled(self.get_base(
                position,
                Status::Failed {
                    reason: message.clone(),
                },
                Vec::new(),
            )));
        }
        let (methods, fingerprint) = self.get_head(position)?;
        let reuse = |attempts: &mut Vec<Attempt>, prior: Attempt| {
            attempts.push(Attempt {
                attempt: ProofAttempt {
                    is_reused: true,
                    ..prior.attempt
                },
                time_used_ms: None,
                ..prior
            });
        };
        if !task.is_started {
            task.is_started = true;
            if let Some(prior) = methods
                .provers
                .first()
                .and_then(|method| self.get_prior(position, &fingerprint, method))
                .filter(|prior| prior.attempt.is_proved)
            {
                let prover = prior.attempt.method.prover.clone();
                reuse(&mut task.attempts, prior);
                return Ok(Step::Settled(self.settle_proved(task, &prover)));
            }
            let sequent = match self.get_prepared(position, &methods, true) {
                Ok(sequent) => sequent,
                Err(ObligationError::Prover(message)) => {
                    return self.refuse(task, &methods, &fingerprint, message);
                }
                Err(error) => return Err(error),
            };
            // Fpfile.fp_writes keeps no trivial result, but adds the fingerprint.
            if matches!(self.obligations[position].kind, ObligationKind::Support)
                && is_trivial(&sequent)?
            {
                self.results
                    .results
                    .get_or_insert_with(fingerprint, KnownAttempts::default);
                return Ok(Step::Settled(self.get_base(
                    position,
                    Status::Trivial,
                    Vec::new(),
                )));
            }
        }
        let sequent = self.get_prepared(position, &methods, true)?;
        while task.next < methods.provers.len() {
            let index = task.next;
            let method = &methods.provers[index];
            let prior = self.get_prior(position, &fingerprint, method);
            if let Some(prior) = prior.clone().filter(|prior| prior.attempt.is_proved) {
                reuse(&mut task.attempts, prior);
                return Ok(Step::Settled(self.settle_proved(task, &method.prover)));
            }
            if let Some(prior) =
                prior.filter(|prior| get_budget(&prior.attempt.method) >= get_budget(method))
            {
                reuse(&mut task.attempts, prior);
                task.failures.push(MethodFailure {
                    reason: format!(
                        "{} failed on an obligation with the same fingerprint",
                        method.prover
                    ),
                    is_decided: true,
                });
                task.next += 1;
                continue;
            }
            let unavailable = dispatch(task.attempts.len(), method);
            if !self.settings.is_proving {
                task.next += 1;
                continue;
            }
            // Prep.prove_with: the Trivial method ends the obligation's methods (Schedule.Immediate
            // true) without a result, whatever the goal. The methods before it keep theirs: an
            // obligation none recorded a result for is untreated at tlapm's end of run, which
            // reports it failed by `fail` with an unexpected error (tlapm_lib's
            // collect_untreated_obligations).
            if method.prover == "trivial" {
                let attempts = std::mem::take(&mut task.attempts);
                return Ok(Step::Settled(self.get_base(
                    position,
                    Status::Failed {
                        reason: "the Trivial method records no result".to_owned(),
                    },
                    attempts,
                )));
            }
            if method.prover == "fail" {
                task.failures.push(MethodFailure {
                    reason: "the Fail method records no result".to_owned(),
                    is_decided: true,
                });
                task.next += 1;
                continue;
            }
            // Prep.prove_with: Cooper's method is gone from tlapm, which warns and saves a failure
            // without running anything.
            if method.prover == "cooper" {
                let attempt = Attempt {
                    attempt: ProofAttempt {
                        method: method.clone(),
                        is_proved: false,
                        is_reused: false,
                    },
                    reason: None,
                    verdict: None,
                    starts_with_verdict: false,
                    solver_output: None,
                    time_used_ms: None,
                    is_skipped: false,
                };
                task.attempts.push(attempt.clone());
                task.failures.push(MethodFailure {
                    reason: format!("cooper failed: {COOPER_WARNING}"),
                    is_decided: true,
                });
                self.save(fingerprint.clone(), attempt);
                task.next += 1;
                continue;
            }
            if !ENCODED.contains(&method.prover.as_str()) {
                skip(
                    task,
                    method,
                    format!("tla-ts has no {} backend", method.prover),
                );
                task.next += 1;
                continue;
            }
            let is_numbered =
                is_smt_lib(&method.prover) && self.has_numbered_case(position, &sequent);
            if is_numbered
                && self.is_count_open
                && let Some(wait) = round_wait
            {
                self.waiting_fingerprints.push(fingerprint);
                return Ok(Step::Blocked(wait));
            }
            let start = if is_numbered { self.case_errors } else { 0 };
            let (encoded, session) =
                match (unavailable, self.cache.texts.get(&(position, index, start))) {
                    (Some(message), _) => (
                        Err(ObligationError::Prover(message)),
                        EncodingSession::default(),
                    ),
                    (_, Some(encoded)) => encoded.clone(),
                    (_, None) => {
                        let mut session = EncodingSession {
                            case_errors: start,
                            ..EncodingSession::default()
                        };
                        let encoded = encode_normalized(
                            &method.prover,
                            self.obligations[position].id,
                            &sequent,
                            method,
                            &self.settings.smt_logic,
                            &mut session,
                            self.settings.flatten_obligations,
                        );
                        let entry = (encoded, session);
                        self.cache
                            .texts
                            .insert((position, index, start), entry.clone());
                        entry
                    }
                };
            if is_numbered {
                self.case_errors = session.case_errors;
            }
            match encoded {
                Ok(text) => {
                    if session.omitted_goal {
                        self.warnings.push(ObligationWarning {
                            text: "; omitted goal (second-order)".into(),
                            channel: Channel::Stderr,
                        });
                    }
                    let request = self.get_request(position, index, method, text)?;
                    task.pending = Some(index);
                    task.next += 1;
                    return Ok(Step::Decide(request));
                }
                Err(ObligationError::Prover(message)) => {
                    task.pending = Some(index);
                    task.next += 1;
                    if let Some(report) = self.answer(task, Answer::Failed(message), None)? {
                        return Ok(Step::Settled(report));
                    }
                }
                Err(ObligationError::Unsupported(message)) => {
                    skip(
                        task,
                        method,
                        format!("{} can't encode {message}", method.prover),
                    );
                    task.next += 1;
                }
                Err(error) => return Err(error),
            }
        }
        let is_decided = task.failures.iter().any(|failure| failure.is_decided);
        let reason = task
            .failures
            .iter()
            .map(|failure| failure.reason.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let attempts = std::mem::take(&mut task.attempts);
        Ok(Step::Settled(self.get_base(
            position,
            if is_decided {
                Status::Failed { reason }
            } else {
                Status::Unsupported { reason }
            },
            attempts,
        )))
    }

    fn answer(
        &mut self,
        task: &mut Task,
        answer: Answer,
        solver_output: Option<String>,
    ) -> Result<Option<Report>> {
        let index = task
            .pending
            .take()
            .ok_or_else(ObligationError::assert_failure)?;
        let (methods, fingerprint) = self.get_head(task.position)?;
        let method = &methods.provers[index];
        let attempt = match answer {
            Answer::Decided {
                verdict,
                starts_with_verdict,
                time_used_ms,
            } => {
                let is_proved = verdict == Verdict::Unsat;
                if !is_proved {
                    task.failures.push(MethodFailure {
                        reason: format!("{} answered {}", method.prover, verdict.name()),
                        is_decided: true,
                    });
                }
                Attempt {
                    attempt: ProofAttempt {
                        method: method.clone(),
                        is_proved,
                        is_reused: false,
                    },
                    reason: (!is_proved).then(|| {
                        if time_used_ms >= method.time_limit_ms.max(self.settings.wait_ms) {
                            "timeout".to_owned()
                        } else {
                            "false".to_owned()
                        }
                    }),
                    verdict: Some(verdict),
                    starts_with_verdict,
                    solver_output,
                    time_used_ms: Some(time_used_ms),
                    is_skipped: false,
                }
            }
            Answer::Unsupported(message) => {
                skip(
                    task,
                    method,
                    format!("{} can't encode {message}", method.prover),
                );
                return Ok(None);
            }
            Answer::Failed(message) => {
                task.failures.push(MethodFailure {
                    reason: format!("{} failed: {message}", method.prover),
                    is_decided: true,
                });
                Attempt {
                    attempt: ProofAttempt {
                        method: method.clone(),
                        is_proved: false,
                        is_reused: false,
                    },
                    reason: Some(message),
                    verdict: None,
                    starts_with_verdict: false,
                    solver_output: None,
                    time_used_ms: None,
                    is_skipped: false,
                }
            }
        };
        let is_proved = attempt.attempt.is_proved;
        task.attempts.push(attempt.clone());
        self.save(fingerprint, attempt);
        if !is_proved {
            return Ok(None);
        }
        Ok(Some(self.settle_proved(task, &method.prover)))
    }

    // Fpfile.add_to_table: of a prover's results for a fingerprint, the table keeps the greatest by
    // Fpfile.order. Of one prover (Fpfile.prover_of_method, which for Isabelle is its tactic): a
    // proof over a failure, of proofs the one with the shorter time limit, of failures the one
    // with the longer, and of two equal the one it held. Of two Isabelle tactics, which share the
    // table's one Isabelle slot, the method that compares greater, by its time limit and then its
    // tactic's text, whether it proved or not.
    fn save(&mut self, fingerprint: String, attempt: Attempt) {
        let attempts = &mut self
            .results
            .results
            .get_or_insert_with(fingerprint, KnownAttempts::default)
            .attempts;
        let prover = attempt.attempt.method.prover.clone();
        let is_merged = self.is_merged;
        let is_greater = !is_merged
            || attempts.get(&prover).is_none_or(|held| {
                let (new, old) = (&attempt.attempt, &held.attempt.attempt);
                let (new_budget, old_budget) = (get_budget(&new.method), get_budget(&old.method));
                if new.method.tactic != old.method.tactic {
                    let tactic = |method: &Method| method.tactic.clone().unwrap_or_default();
                    return new_budget > old_budget
                        || (new_budget == old_budget && tactic(&new.method) > tactic(&old.method));
                }
                match (new.is_proved, old.is_proved) {
                    (true, false) => true,
                    (false, true) => false,
                    (true, true) => old_budget > new_budget,
                    (false, false) => new_budget > old_budget,
                }
            });
        if is_greater {
            attempts.insert(prover, KnownAttempt::new(attempt));
        }
    }

    fn prove(&mut self, position: usize) -> Result<Proving> {
        if !matches!(self.obligations[position].kind, ObligationKind::Error(_)) {
            let (_, fingerprint) = self.get_head(position)?;
            if self.waiting_fingerprints.contains(&fingerprint) {
                self.is_count_open = true;
                return Ok(Proving::Waiting);
            }
        }
        let mut task = Task::new(position);
        loop {
            match self.step(&mut task, Some(()), &mut |_, _| None)? {
                Step::Settled(report) => return Ok(Proving::Settled(report)),
                Step::Blocked(()) => return Ok(Proving::Waiting),
                Step::Decide(request) => match (self.answers)(&request.key) {
                    Some(answer) => {
                        if let Some(report) = self.answer(&mut task, answer, None)? {
                            return Ok(Proving::Settled(report));
                        }
                    }
                    None => {
                        if !self.requests.iter().any(|known| known.key == request.key) {
                            self.requests.push(request);
                        }
                        let (methods, fingerprint) = self.get_head(position)?;
                        let sequent = self.get_prepared(position, &methods, true)?;
                        self.is_count_open |= methods.provers[task.next..]
                            .iter()
                            .any(|later| is_smt_lib(&later.prover))
                            && self.has_numbered_case(position, &sequent);
                        self.waiting_fingerprints.push(fingerprint);
                        return Ok(Proving::Waiting);
                    }
                },
            }
        }
    }
}

fn skip(task: &mut Task, method: &Method, reason: String) {
    task.attempts.push(Attempt {
        attempt: ProofAttempt {
            method: method.clone(),
            is_proved: false,
            is_reused: false,
        },
        reason: Some(reason.clone()),
        verdict: None,
        starts_with_verdict: false,
        solver_output: None,
        time_used_ms: None,
        is_skipped: true,
    });
    task.failures.push(MethodFailure {
        reason,
        is_decided: false,
    });
}

/// The driver as tlapm's scheduler runs it (`Schedule.run`): the caller starts each task, evaluates
/// its thunks when the scheduler would (`step`), and hands each decision's answer back when it is
/// made (`answer`), so that each thunk reads the results saved by then.
pub struct Prover<'a> {
    run: Run<'a>,
}

impl<'a> Prover<'a> {
    pub fn new(
        obligations: &'a [PrintedObligation],
        cache: &'a mut Cache,
        settings: &'a Settings,
    ) -> Prover<'a> {
        Prover {
            run: Run {
                obligations,
                answers: &|_| None,
                cache,
                settings,
                results: settings.known.clone(),
                case_errors: 0,
                warnings: Vec::new(),
                is_waiting: false,
                is_count_open: false,
                waiting_fingerprints: Vec::new(),
                texts: HashMap::new(),
                requests: Vec::new(),
                is_merged: true,
            },
        }
    }

    /// Evaluates the task's thunks from where it left off, up to a decision or its end. An error
    /// that is neither unsupported nor a prover's ends the run.
    /// What the frontends printed since the last call, as they ran (Util.printf and Util.eprintf
    /// of Expr.Action, and Prep.expand_enabled_cdot's own line).
    pub fn take_warnings(&mut self) -> Vec<ObligationWarning> {
        std::mem::take(&mut self.run.warnings)
    }

    pub fn step(&mut self, task: &mut Task) -> Result<Step> {
        self.step_with_dispatches(task, &mut |_, _| {})
    }

    pub fn step_with_dispatches(
        &mut self,
        task: &mut Task,
        dispatch: &mut dyn FnMut(usize, &Method),
    ) -> Result<Step> {
        self.step_with_probe(task, &mut |count, method| {
            dispatch(count, method);
            None
        })
    }

    /// A failure to locate the selected backend precedes encoding its input in Prep.gen_smt_solve.
    pub fn step_with_probe(
        &mut self,
        task: &mut Task,
        dispatch: &mut dyn FnMut(usize, &Method) -> Option<String>,
    ) -> Result<Step> {
        match self.run.step(task, None, dispatch) {
            Err(error) => self.settle_error(task, error).map(Step::Settled),
            step => step,
        }
    }

    /// The answer to the decision the task's last step asked for; its report where it settles it.
    pub fn answer(&mut self, task: &mut Task, answer: Answer) -> Result<Option<Report>> {
        self.answer_with_output(task, answer, None)
    }

    pub fn answer_with_output(
        &mut self,
        task: &mut Task,
        answer: Answer,
        solver_output: Option<String>,
    ) -> Result<Option<Report>> {
        match self.run.answer(task, answer, solver_output) {
            Err(error) => self.settle_error(task, error).map(Some),
            answered => answered,
        }
    }

    fn settle_error(&self, task: &Task, error: ObligationError) -> Result<Report> {
        let status = match error {
            ObligationError::Unsupported(reason) => Status::Unsupported { reason },
            ObligationError::Prover(reason)
            | ObligationError::Method {
                message: reason, ..
            } => Status::Failed { reason },
            error => return Err(error),
        };
        Ok(self.run.get_base(task.position, status, Vec::new()))
    }

    pub fn default_methods(&self) -> Option<&[Method]> {
        self.run.settings.default_methods.as_deref()
    }

    pub fn pending_method(&mut self, task: &Task) -> Result<(String, Method)> {
        let (methods, fingerprint) = self.run.get_head(task.position)?;
        let method = task
            .pending
            .and_then(|index| methods.provers.get(index))
            .ok_or_else(ObligationError::assert_failure)?;
        Ok((fingerprint, method.clone()))
    }

    /// The location of set-logic in the file tlapm writes for the pending SMT method.
    pub fn smt_logic_line(&mut self, task: &Task) -> Result<usize> {
        let (methods, _) = self.run.get_head(task.position)?;
        let method = task
            .pending
            .and_then(|index| methods.provers.get(index))
            .ok_or_else(ObligationError::assert_failure)?;
        let prepared = self.run.get_prepared(task.position, &methods, false)?;
        prove_obligations::ship::smt_logic_line(
            &prepared,
            method.rlimit.is_some(),
            self.run.settings.flatten_obligations,
        )
    }

    /// The obligation's fingerprint and its methods' provers.
    pub fn get_methods(&mut self, position: usize) -> Result<(String, Vec<String>)> {
        if matches!(
            self.run.obligations[position].kind,
            ObligationKind::Error(_)
        ) {
            return Ok((String::new(), Vec::new()));
        }
        let (methods, fingerprint) = self.run.get_head(position)?;
        Ok((
            fingerprint,
            methods
                .provers
                .iter()
                .map(|method| method.prover.clone())
                .collect(),
        ))
    }

    /// Whether an SMT method of the obligation would number its CASE errors from the run's count.
    pub fn is_numbering(&mut self, position: usize) -> Result<bool> {
        if matches!(
            self.run.obligations[position].kind,
            ObligationKind::Error(_)
        ) {
            return Ok(false);
        }
        let (methods, _) = self.run.get_head(position)?;
        let sequent = self.run.get_prepared(position, &methods, false)?;
        Ok(self.run.has_numbered_case(position, &sequent))
    }

    /// The thunks of the task not evaluated yet, by index into its methods.
    pub fn get_next(&self, task: &Task) -> usize {
        task.next
    }

    /// What each prover concluded for each fingerprint, which the fingerprints file saves.
    pub fn into_results(self) -> KnownResults {
        self.run.results
    }
}

/// One round of proving `obligations`, with the decisions `answers` gives by key.
pub fn prove_obligations(
    obligations: &[PrintedObligation],
    answers: &dyn Fn(&str) -> Option<Answer>,
    cache: &mut Cache,
) -> Result<Round> {
    prove_obligations_with(obligations, answers, cache, &Settings::default())
}

/// `prove_obligations` as tlapm's command line sets it.
pub fn prove_obligations_with(
    obligations: &[PrintedObligation],
    answers: &dyn Fn(&str) -> Option<Answer>,
    cache: &mut Cache,
    settings: &Settings,
) -> Result<Round> {
    let mut run = Run {
        obligations,
        answers,
        cache,
        settings,
        results: settings.known.clone(),
        case_errors: 0,
        warnings: Vec::new(),
        is_waiting: false,
        is_count_open: false,
        waiting_fingerprints: Vec::new(),
        texts: HashMap::new(),
        requests: Vec::new(),
        is_merged: false,
    };
    let mut round = Round::default();
    for (position, obligation) in obligations.iter().enumerate() {
        let proving = match run.prove(position) {
            Ok(proving) => proving,
            Err(ObligationError::Unsupported(reason)) => Proving::Settled(Report {
                id: obligation.id,
                location: obligation.location.clone(),
                text: obligation.text.clone(),
                status: Status::Unsupported { reason },
                attempts: Vec::new(),
            }),
            Err(
                ObligationError::Prover(reason)
                | ObligationError::Method {
                    message: reason, ..
                },
            ) => Proving::Settled(Report {
                id: obligation.id,
                location: obligation.location.clone(),
                text: obligation.text.clone(),
                status: Status::Failed { reason },
                attempts: Vec::new(),
            }),
            Err(_) if run.is_waiting => break,
            Err(error) => {
                round.error = Some(error);
                break;
            }
        };
        match proving {
            Proving::Settled(report) if !run.is_waiting => round.reports.push(report),
            Proving::Settled(_) => {}
            Proving::Waiting => run.is_waiting = true,
        }
    }
    round.requests = run.requests;
    round.results = run.results;
    Ok(round)
}
