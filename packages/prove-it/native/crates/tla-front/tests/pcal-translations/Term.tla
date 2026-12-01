---- MODULE Term ----
\* PlusCal options (-termination)
EXTENDS Naturals, Sequences, TLC
(* --algorithm Term
variables x = 0;
begin
A: x := 1;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "c7c2f7cb" /\ chksum(tla) = "47dbf831")
VARIABLES pc, x

vars == << pc, x >>

Init == (* Global variables *)
        /\ x = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ x' = 1
     /\ pc' = "Done"

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(Next)

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
