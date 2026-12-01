---- MODULE Defs ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Defs
variables queue = <<>>, x = 0;
define
  Empty == queue = <<>>
  Size == Len(queue)
end define;
begin
A: while x < 3 do
     queue := Append(queue, x) || x := x + 1;
   end while;
B: await ~Empty;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "3798fa11" /\ chksum(tla) = "a4cd2c02")
VARIABLES pc, queue, x

(* define statement *)
Empty == queue = <<>>
Size == Len(queue)


vars == << pc, queue, x >>

Init == (* Global variables *)
        /\ queue = <<>>
        /\ x = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ IF x < 3
           THEN /\ /\ queue' = Append(queue, x)
                   /\ x' = x + 1
                /\ pc' = "A"
           ELSE /\ pc' = "B"
                /\ UNCHANGED << queue, x >>

B == /\ pc = "B"
     /\ ~Empty
     /\ pc' = "Done"
     /\ UNCHANGED << queue, x >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
