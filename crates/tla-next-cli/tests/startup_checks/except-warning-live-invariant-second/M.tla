---- MODULE M ----
EXTENDS Naturals
VARIABLE x
f == [i \in 1..2 |-> i]
Next == x < 5 /\ [f EXCEPT ![9] = 1] = f /\ x' = x + 1
Spec == x = 0 /\ [][Next]_x /\ WF_x(Next)
Live == <>(x = 5)
Inv == x # 2
====
