---- MODULE CDefs ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm CDefs {
variables q = <<>>;
define { Empty == q = <<>> }
{ while (TRUE) { q := Append(q, 1); q := Tail(q) } }
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "5aa75535" /\ chksum(tla) = "d235fc3d")
VARIABLES pc, q

(* define statement *)
Empty == q = <<>>


vars == << pc, q >>

Init == (* Global variables *)
        /\ q = <<>>
        /\ pc = "Lbl_1"

Lbl_1 == /\ pc = "Lbl_1"
         /\ q' = Append(q, 1)
         /\ pc' = "Lbl_2"

Lbl_2 == /\ pc = "Lbl_2"
         /\ q' = Tail(q)
         /\ pc' = "Lbl_1"

Next == Lbl_1 \/ Lbl_2

Spec == Init /\ [][Next]_vars

\* END TRANSLATION 
====
