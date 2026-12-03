---- MODULE Fun ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Fun
variables f = [i \in 1..3 |-> 0], g = [i \in 1..3 |-> [j \in 1..2 |-> 0]];
begin
A: f[1] := 2 || g[1][2] := f[1];
B: f[2] := f[1] + 1;
   g[2][1] := f[2];
C: f := [f EXCEPT ![3] = 9];
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "3b1629d0" /\ chksum(tla) = "66a7924d")
VARIABLES pc, f, g

vars == << pc, f, g >>

Init == (* Global variables *)
        /\ f = [i \in 1..3 |-> 0]
        /\ g = [i \in 1..3 |-> [j \in 1..2 |-> 0]]
        /\ pc = "A"

A == /\ pc = "A"
     /\ /\ f' = [f EXCEPT ![1] = 2]
        /\ g' = [g EXCEPT ![1][2] = f[1]]
     /\ pc' = "B"

B == /\ pc = "B"
     /\ f' = [f EXCEPT ![2] = f[1] + 1]
     /\ g' = [g EXCEPT ![2][1] = f'[2]]
     /\ pc' = "C"

C == /\ pc = "C"
     /\ f' = [f EXCEPT ![3] = 9]
     /\ pc' = "Done"
     /\ g' = g

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B \/ C
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
