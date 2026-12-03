---- MODULE Goto ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Goto
variables x = 0;
begin
A: x := x + 1;
   if x < 3 then goto A; end if;
B: goto Done;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "8f2ba9f7" /\ chksum(tla) = "af847b4d")
VARIABLES pc, x

vars == << pc, x >>

Init == (* Global variables *)
        /\ x = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ x' = x + 1
     /\ IF x' < 3
           THEN /\ pc' = "A"
           ELSE /\ pc' = "B"

B == /\ pc = "B"
     /\ pc' = "Done"
     /\ x' = x

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
