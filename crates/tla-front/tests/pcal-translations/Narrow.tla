---- MODULE Narrow ----
\* PlusCal options (-lineWidth 60)
EXTENDS Naturals, Sequences, TLC
(* --algorithm Narrow
variables alpha = 0, beta = 0, gamma = 0, delta = 0, epsilon = 0, zeta = 0, eta = 0, theta = 0, iota = 0, kappa = 0, lambda = 0, mu = 0;
begin
A: alpha := 1;
B: if beta = 0 then gamma := 1; with v \in 1..2 do assert alpha + beta + gamma + delta + epsilon + zeta < v * 1000 end with; else delta := 2; epsilon := 3; end if;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "406da0ec" /\ chksum(tla) = "7dc3619c")
VARIABLES pc, alpha, beta, gamma, delta, epsilon, zeta, eta, 
          theta, iota, kappa, lambda, mu

vars == << pc, alpha, beta, gamma, delta, epsilon, zeta, 
           eta, theta, iota, kappa, lambda, mu >>

Init == (* Global variables *)
        /\ alpha = 0
        /\ beta = 0
        /\ gamma = 0
        /\ delta = 0
        /\ epsilon = 0
        /\ zeta = 0
        /\ eta = 0
        /\ theta = 0
        /\ iota = 0
        /\ kappa = 0
        /\ lambda = 0
        /\ mu = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ alpha' = 1
     /\ pc' = "B"
     /\ UNCHANGED << beta, gamma, delta, epsilon, zeta, eta, 
                     theta, iota, kappa, lambda, mu >>

B == /\ pc = "B"
     /\ IF beta = 0
           THEN /\ gamma' = 1
                /\ \E v \in 1..2:
                     Assert(alpha + beta + gamma' + delta + epsilon + zeta < v * 1000, 
                            "Failure of assertion at line 8, column 52.")
                /\ UNCHANGED << delta, epsilon >>
           ELSE /\ delta' = 2
                /\ epsilon' = 3
                /\ gamma' = gamma
     /\ pc' = "Done"
     /\ UNCHANGED << alpha, beta, zeta, eta, theta, iota, 
                     kappa, lambda, mu >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
