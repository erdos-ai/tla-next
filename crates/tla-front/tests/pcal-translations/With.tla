---- MODULE With ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm With
variables s = {1, 2, 3}, x = 0, y = 0;
begin
A: with e \in s do
     x := e;
   end with;
B: with e \in s, f = e + 1 do
     x := e;
     y := f + x;
   end with;
C: with g = x do y := g end with;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "5c005b5" /\ chksum(tla) = "282ec9f4")
VARIABLES pc, s, x, y

vars == << pc, s, x, y >>

Init == (* Global variables *)
        /\ s = {1, 2, 3}
        /\ x = 0
        /\ y = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ \E e \in s:
          x' = e
     /\ pc' = "B"
     /\ UNCHANGED << s, y >>

B == /\ pc = "B"
     /\ \E e \in s:
          LET f == e + 1 IN
            /\ x' = e
            /\ y' = f + x'
     /\ pc' = "C"
     /\ s' = s

C == /\ pc = "C"
     /\ LET g == x IN
          y' = g
     /\ pc' = "Done"
     /\ UNCHANGED << s, x >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B \/ C
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
