---- MODULE CFair ----
EXTENDS Naturals, Sequences, TLC
(* --fair algorithm CFair {
variable n = 0;
{ l: n := n + 1; goto l; }
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "7c28162a" /\ chksum(tla) = "c52dc501")
VARIABLES pc, n

vars == << pc, n >>

Init == (* Global variables *)
        /\ n = 0
        /\ pc = "l"

l == /\ pc = "l"
     /\ n' = n + 1
     /\ pc' = "l"

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == l
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(Next)

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
