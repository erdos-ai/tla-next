# Distributed model checking: a design

Prove It has no counterpart of TLC's distributed mode, which spreads one check over several
machines. This is the plan for one. Nothing here is built into the engine yet; `tools/distributed`
is a prototype of the protocol on a stand-in transition system, described at the end.

TLC's side is read from `tlaplus/tlaplus` at `TLC_COMMIT`, `tlc2/tool/distributed/`. No run of
distributed TLC was recorded for this document: every claim about what TLC prints is from its
source, and is marked where a recording has to settle it first.

## 1. What TLC does

Three kinds of process, joined by Java RMI (remote method calls, with the arguments sent in Java's
object serialization):

- **The server** (`TLCServer`, launched as `java tlc2.tool.distributed.TLCServer <options> Spec`)
  owns the queue of unexplored states and the trace file, computes the initial states itself
  (`doInit`), and opens an RMI registry on port 10997 (`-Dtlc2.tool.distributed.TLCServer.port`).
- **Workers** (`TLCWorker <server host>`) hold no state between calls. A worker fetches the spec
  and configuration from the server (`getSpecFileName`, `getFile`) and then answers one call,
  `getNextStates(TLCState[])`: it computes the successors of each state, drops those in its own
  cache of recent fingerprints, sorts the rest by fingerprint, asks the fingerprint set which are
  unseen (`containsBlock`), checks the invariants of those (`checkState`), and returns the unseen
  states inside the constraints with their fingerprints.
- **Fingerprint servers** (`DistributedFPSet <server host>`), optional. Without them the server
  holds the set itself (`NonDistributedFPSetManager`). With them, the server waits for
  `-Dtlc2.tool.distributed.TLCServer.expectedFPSetCount` of them to register before it starts.

A *fingerprint* is the 64-bit hash TLC keeps of each state instead of the state. The *fingerprint
set* is the set of those hashes: a state is new when its fingerprint isn't in it.

**How the work is split.** One server thread per worker (`TLCServerThread`) takes a block of
states off the queue, the queue's size divided by the number of workers
(`BlockSelector.getBlockSize`), sends it, and on the reply puts the returned fingerprints into the
set itself (`putBlock`). The states whose put found them new are written to the trace and
enqueued. The put is the server's and not the worker's so that a worker that dies half way through
a block leaves the set as it was (the comment at `TLCServerThread.run`).

**How the set is split.** `FPSetManager.getFPSetIndex` is `(fp & mask) % numOfServers()`, where
`mask` keeps the fingerprint's low bits, enough for the expected count rounded up to a power of
two (`DynamicFPSetManager`). The low bits of the fingerprint choose the server.

**Failures.**

- A worker that stops answering: its block goes back on the queue
  (`handleRemoteWorkerLost`, `stateQueue.sEnqueue(states)`) and the server prints `TLC worker
  connection lost`. Nothing is lost, since the worker put nothing into the set.
- A reply too large to send: the block is halved and sent again
  (`TLC_DISTRIBUTED_EXCEED_BLOCKSIZE`).
- A fingerprint server that stops answering: `FPSetManager.reassign` points its slot at the next
  live server. That server never held the lost fingerprints, so the states behind them are found
  new a second time. The search still ends, but it repeats work and counts those states twice in
  its distinct states. When no server is left the check fails.
- The server itself: `-checkpoint` and `-recover` as in the one-machine checker; the server's
  checkpoint asks each fingerprint server to write its own (`fpSetManager.checkpoint`).

**What it leaves out.** `TLCApp` has no liveness checking, rejects `TLCGet` and `TLCSet`
(`TLC_FEATURE_UNSUPPORTED`, "TLCSet & TLCGet operators not supported by distributed TLC."), and
ignores `-coverage` with a warning.

**What it prints.** Besides the one-machine checker's lines: `TLC server at <host> is ready`,
`Registration for worker at <uri> completed`, `<n> out of <m> FPSet server(s) registered`,
`TLC worker connection lost <uri>`, and per worker at the end `Worker: <uri> Sent: <n> Rcvd: <n>
CacheRatio: <r>`. The order states are found in depends on which worker answers first, so the
number of states generated, the trace reported for a violation, and which of two violations is
reported can differ from run to run. Generated states are `workerStatesGenerated +
fpSetManager.getStatesSeen()` (`TLCServer.getStatesGenerated`), which is not the one-machine
count; a recording has to say by how much.

## 2. What compatible means here

Prove It's rule is the reference's output byte for byte, or a decline. Distributed TLC's output
is not a function of its input, so the rule needs a reading for this mode. Three levels, the
first two proposed and the third declined:

1. **Same command lines.** `prove-it [<JVM option>]... tlc2.tool.distributed.TLCServer <option>...
   Spec`, `... tlc2.tool.distributed.TLCWorker <host>` and `...
   tlc2.tool.distributed.fp.DistributedFPSet <host>` launch the three roles, with TLCApp's options
   and the `-Dtlc2.tool.distributed.*` properties (`TLCServer.port`, `.expectedFPSetCount`,
   `.report`, `.vetoCleanup`; `TLCWorker.threadCount`). `args.rs` accepts two main classes today
   (`JAVA_MAIN_CLASSES`); these are three more. A script that starts distributed TLC starts
   distributed Prove It by changing `java -cp tla2tools.jar` to `prove-it`.
2. **Same output where TLC's is determined.** The verdict, the distinct states, the depth, the
   lines above in TLC's words, and exit codes. For what TLC leaves to timing, Prove It prints one
   of the outputs TLC could have printed: specifically the one where the workers happen to answer
   in order, which is the one-worker search's order (section 3). Parity then compares what is
   determined exactly, and checks the rest for membership: the reported trace is a real
   counterexample of the same invariant, and the generated count is one TLC's formula gives for
   some schedule. Whether the one-worker order's generated count is reachable by TLC's formula is
   the open question a recording answers; if it is not, the run declines the count's line and
   that is listed in `fallback.md`.
3. **Not the same wire.** A Prove It worker cannot serve a Java `TLCServer`, nor the reverse.
   RMI's wire format is Java object serialization of `TLCState`, of TLC's `Value` classes, and of
   the `IFPSetManager` object itself, which the server ships to the workers as code-carrying
   state. Speaking it means reimplementing JRMP and the serialized form of TLC's internals, which
   change between TLC commits, in a codebase that takes no dependencies. Mixed clusters are
   declined: a Prove It role that is contacted by a JVM peer answers nothing RMI understands, and
   the JVM side fails with its own connection error.

The features TLC leaves out stay out, with TLC's messages: a spec with a liveness property or
`TLCGet`/`TLCSet` gets what `TLCServer` prints for it.

## 3. Partitioning the work

The engine's search is already level-synchronous (`parallel.md`): the states at depth `d` are all
expanded before any at `d + 1`. Threads claim *runs* (contiguous slices) of the level, expand them
against a frozen store, and keep their *candidates*, the successors not found before the level, in
the order found. At the *barrier*, the end of the level, the coordinator walks the runs in the
order of their first states and admits each candidate whose fingerprint is still new. That gives
the numbering, parents and counts of TLC with one worker, at any thread count.

Distribution keeps that shape and moves the threads to other machines:

- **The coordinator** (the `TLCServer` role) holds the level, the states' arrays, the trace
  (parents), and the merge. It is the only process that decides what is new.
- **A worker** (the `TLCWorker` role) holds the compiled spec and nothing of the search. Its one
  request is `Expand(level, run, states)` and its reply is, for each state of the run in order,
  the number of successors generated and its candidates in generation order: the state's values,
  its key under a VIEW or symmetry, its fingerprint, and what its invariants' check found. This
  is `expand_claimed`'s `Expanded`, sent instead of returned.
- **Runs** are cut as `Level::claim` cuts them: long while much of the level is left, short at
  its end, so that workers finish together. The coordinator hands a run to whichever worker asks
  next, which balances machines of different speeds without measuring them.

Because the merge is by (run, position in run) and never by arrival time, the result is the
one-worker search's whatever the machines, their number, or their failures. That is the property
section 2 leans on, and it is one TLC's distributed mode does not have.

**What a worker may assume is seen.** A thread today reads `before`, the states found before the
level, to drop duplicates early. A remote worker has no `before`. It drops a successor only if it
is in the worker's own cache of fingerprints it has already returned in this level; TLC's worker
does the same with its cache. The cache keeps, for each fingerprint, the earliest run the worker
returned it in, and drops a successor only where that run is the current one or an earlier one: a
run handed back by a lost worker can reach a worker that has already answered later runs, and
taking its states for returned would give them a later run's parent (the prototype's
`keeps_the_first_parent_when_a_run_comes_late`). Duplicates of earlier levels travel to the coordinator and die in
the merge. Section 4's `ContainsBlock` lets a worker filter against the shards first, which is
TLC's `containsBlock`; it is an optimization only, since a state another run finds in the same
level is not in any shard yet.

**Invariants are checked on the worker**, as TLC does, and once per state per worker rather than
once per state: the `Claims` table that lets threads split that work is shared memory and has no
cheap remote counterpart. A violation's report is the reply's; the coordinator stops the level at
the first run, in order, whose reply holds one, discards later runs, and expands that state again
itself for the trace, as the threaded search does at `stop`.

**Values on the wire.** Workers and coordinator each intern values in a store of their own, so
ids mean nothing across processes. States travel in `tla_values::transfer`'s encoding, the one
checkpoints and the state log use, which already round-trips to the same ids in interning order.
What it has no tag for (a function TLC keeps lazy, `Nat`, `Int`, `STRING` as values of a
variable) is a decline of the distributed run, listed in `fallback.md` until the encoding grows.
Fingerprints are computed on the worker and trusted by the coordinator; all processes must hold
the same irreducible polynomial (`-fp`), which the coordinator sends at registration as TLC's
`getIrredPolyForFP` does.

**What runs on the coordinator alone.** The cases `parallel.md` lists as one-thread levels run on
the coordinator without workers: levels under 2,048 states, anything that prints or reads a
register once TLC has started, ToString's ranking. The initial states are the coordinator's, as
`doInit` is the server's.

## 4. Partitioning the fingerprint set

The set is what outgrows one machine first: 8 bytes a state, against a queue that holds one level.
So the set is split into *shards*, each on a fingerprint server (the `DistributedFPSet` role).

- **Which shard.** TLC takes the fingerprint's low bits. The engine's table takes a
  fingerprint's home slot from its *leading* bits (`home_slot`), and `FingerprintSet::fill`
  already gives each thread a contiguous range of slots to decide. A shard is such a range moved
  to another machine: shard `i` of `2^k` holds the fingerprints whose top `k` bits are `i`, and
  uses the remaining bits for its own table. The choice of bits is not observable in TLC's
  output, so leading bits are compatible; they keep one rule for threads and machines.
- **The request** is `PutBlock(fingerprints) -> bits`: insert each in order, answer one bit each,
  set where it was new. Equal fingerprints go to the same shard, and the coordinator sends each
  shard its candidates in merge order, so the first in merge order wins on every shard, exactly
  as in `fill`. The shards answer in parallel, and the coordinator gathers the bits back into
  merge order.
- **Only the coordinator puts.** TLC's reason holds here too: a worker that dies leaves the set
  untouched. `ContainsBlock` is the read-only request workers may use.
- **Where the search records a graph**, the shard's bit is not enough: the merge needs each seen
  state's index. A shard then stores the state's index beside its fingerprint and answers with
  it, as `fill` reads it locally. Distributed TLC checks no liveness, so this is needed only if
  Prove It goes past TLC here, which this design does not propose.

With no fingerprint servers started, the coordinator holds the one shard, as TLC's
`NonDistributedFPSetManager` does. That is the first milestone and is useful alone: expansion,
not the set, is what bounds most models' time.

## 5. How the processes talk

TCP, one connection per worker or shard to the coordinator, opened by the worker or shard to the
port TLC's registry would have used (10997), so the same firewall rules serve. No shard-to-worker
connection is needed until `ContainsBlock` is built. The standard library's `TcpStream` is enough;
there is no dependency to add.

A message is a frame: a 4-byte little-endian length, a 1-byte kind, the payload. Payloads are
little-endian integers and `transfer`'s words. The kinds:

| Kind | From | Payload |
|---|---|---|
| `Hello` | worker, shard | protocol version, role, Prove It version, host name and port for TLC's lines |
| `Welcome` | coordinator | fingerprint polynomial, shard count, `-deadlock`, and for a worker the spec's and configuration's bytes and every module they extend (TLC's `getFile`) |
| `Expand` | coordinator | level number, run number, the run's states |
| `Expanded` | worker | level and run numbers, successor counts, candidates, the first failure if any |
| `PutBlock` / `ContainsBlock` | coordinator / worker | fingerprints |
| `Bits` | shard | one bit a fingerprint |
| `Load` | coordinator | fingerprints to rebuild a shard from (section 6) |
| `Checkpoint` / `Committed` | coordinator / shard | checkpoint name |
| `Ping` / `Pong` | either | none |
| `Exit` | coordinator | whether to delete the shard's files |

`Hello` carries the Prove It version because a worker must compile the spec to the same program as
the coordinator: a version mismatch is refused at `Welcome` rather than discovered as a wrong
fingerprint. A worker compiles the spec from the bytes in `Welcome`, never from its own disk.

A frame larger than a peer will take is the case TLC's block halving handles. Here the
coordinator caps a run's encoded size when it cuts it, and a worker splits a reply over the cap
into several `Expanded` frames with a continuation flag, so no retry is needed.

There is no authentication or encryption, as in TLC's RMI. The roles bind where TLC's do and the
documentation says what TLC's says: run it on a network you trust.

## 6. Recovering from failures

The repo's rule is no timeouts: a check runs until it finishes or the user stops it. So a peer is
lost when its connection closes or resets, which the kernel reports, and never because it was
slow. TCP keepalive (the `Ping` above, sent when a connection has been idle) makes a machine that
vanished without closing its sockets show up as a reset. TLC's own 60-second liveness timer has
the same purpose.

- **A worker is lost.** Its outstanding runs go back to the level's unclaimed runs and another
  worker takes them. Expansion is a function of the run's states, so the second answer is the
  first's, and the merge is unchanged. The coordinator prints TLC's `TLC worker connection lost`
  line. With no workers left the coordinator expands the rest itself, where TLC waits for one to
  register; that difference is listed in `fallback.md`.
- **A worker joins mid-run.** It gets `Welcome` and starts claiming runs at once. Nothing else
  changes.
- **A shard is lost.** Here the design departs from TLC on purpose. TLC's `reassign` lets the
  successor answer for the lost shard with none of its fingerprints, and the distinct count goes
  wrong. Prove It's coordinator holds every admitted state's fingerprint already, in the states'
  arrays (`States::fingerprints`) that back the trace. It picks a replacement, a spare shard
  server or a surviving one taking a second range, sends the lost range's fingerprints in a
  `Load`, and then repeats the `PutBlock` that failed. The set is exactly what it was, so counts
  stay exact. The cost is the coordinator's memory for those fingerprints, which is why TLC keeps
  them on disk in the trace file; section 8 lists moving them there.
- **The coordinator is lost.** The run is over; this is what checkpoints are for. A checkpoint is
  taken at a barrier, when no `Expand` or `PutBlock` is outstanding, so it needs no suspension
  protocol like `stateQueue.suspendAll`: the coordinator writes the level and the trace, sends
  `Checkpoint` to every shard, and commits when each answers `Committed`. Recovery with `-recover`
  restarts the coordinator, which waits for the same number of shards to register and recover
  their ranges, or rebuilds them by `Load` from its trace if a shard's files are gone. `-checkpoint`
  and `-recover` decline in the one-machine binary today (`args.rs`), so the one-machine
  checkpoint has to land first; the distributed one is that plus the two frames.
- **A violation or an evaluation error on a worker** is a reply, not a failure, as TLC's
  `WorkerException` is.

A run lost and reassigned changes no output but the `connection lost` line and the final `Sent`
and `Rcvd` figures, which count what each worker was sent.

## 7. Order of work

1. `tlc2.tool.distributed.TLCServer` as a main class with TLCApp's options, run on one machine
   with no workers allowed to register: the option table, TLC's server lines, its refusals
   (liveness, `TLCGet`). Record distributed TLC's output on the corpus first; this settles the
   generated count (section 2).
2. `Expand`/`Expanded` behind `expand_level`, the remote worker as a third kind of `Reached`
   beside the thread's `Candidates`. Parity: the state log with two local worker processes is
   byte-identical to the one-thread log, the acceptance `parallel.md` used for threads.
3. Worker loss and joining, tested by killing worker processes at fixed states (the
   `PROVE_IT_STOP_AT` pattern).
4. Shards: `PutBlock` in place of `fill`'s threads, then `Load`.
5. One-machine `-checkpoint` and `-recover`, then the distributed checkpoint.
6. `ContainsBlock` from workers, if step 2's measurements show duplicates of earlier levels
   dominate the traffic.

## 8. Open questions

- **The generated count** distributed TLC prints, against the one-worker count (section 2).
- **Whether the barrier costs too much across machines.** A level's merge is serial on the
  coordinator, 10 to 25% of a level on Commit at four threads (`parallel.md`). With remote
  workers the expansion side scales and the merge does not. Shards parallelize its lookups; the
  import of values does not move. To be measured on Depot before step 4 is planned in detail.
- **Coordinator memory.** It holds every state's values for the trace, where TLC holds a queue on
  disk and 16 bytes a state in the trace file. Distribution makes larger models reachable, so the
  states' arrays moving to disk becomes the next bound; it is the same work one-machine runs need
  for large models and is not specific to this design.
- **Symmetry and VIEW** under distribution follow the threaded rules (each occurrence carries its
  own state), but the worker's cache must key on the same key the coordinator merges on. Covered
  by the state-log acceptance, not yet thought through beyond that.

## 9. The prototype

`tools/distributed` runs the protocol of sections 3 to 6 as separate processes on one machine,
over loopback TCP, on a stand-in transition system (a ring of counters, each state a `u64`)
rather than a TLA+ spec. It shows the parts of the design that don't depend on the evaluator:

- a coordinator, workers and fingerprint shards as processes of one binary, framed as in
  section 5;
- level-synchronous expansion with runs merged in run order, and shards chosen by the
  fingerprint's leading bits and fed in merge order;
- the result (the order states are numbered in, each one's parent, the counts) identical to a
  one-process breadth-first search, at any number of workers and shards;
- a worker killed mid-level, whose runs another worker repeats, and a shard killed mid-run, whose
  range is rebuilt on a survivor by `Load`, each leaving the result identical.

Its tests (`cargo test -p distributed`) check each of those. It does not evaluate TLA+, encode
values, or checkpoint, and it is not linked into the `prove-it` binary.
