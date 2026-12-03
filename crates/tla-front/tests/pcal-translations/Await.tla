---- MODULE Await ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Await
variables flag = FALSE, n \in 1..3, buffer = <<>>;
begin
A: flag := TRUE;
B: await flag /\ n > 0;
   buffer := Append(buffer, n);
C: print buffer;
   skip;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "70134db5" /\ chksum(tla) = "bfd7b2cc")
VARIABLES pc, flag, n, buffer

vars == << pc, flag, n, buffer >>

Init == (* Global variables *)
        /\ flag = FALSE
        /\ n \in 1..3
        /\ buffer = <<>>
        /\ pc = "A"

A == /\ pc = "A"
     /\ flag' = TRUE
     /\ pc' = "B"
     /\ UNCHANGED << n, buffer >>

B == /\ pc = "B"
     /\ flag /\ n > 0
     /\ buffer' = Append(buffer, n)
     /\ pc' = "C"
     /\ UNCHANGED << flag, n >>

C == /\ pc = "C"
     /\ PrintT(buffer)
     /\ TRUE
     /\ pc' = "Done"
     /\ UNCHANGED << flag, n, buffer >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B \/ C
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
