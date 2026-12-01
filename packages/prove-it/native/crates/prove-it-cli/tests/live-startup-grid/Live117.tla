---- MODULE Live117 ----
EXTENDS Naturals, Sequences, TLC
CONSTANT C
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
D == TRUE /\ \A i \in {1} : \A j \in {} : FALSE
====
