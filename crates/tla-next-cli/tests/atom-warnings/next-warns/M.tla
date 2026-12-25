---- MODULE M ----
EXTENDS Naturals
VARIABLES x, f
vars == <<x, f>>
Init == x = 0 /\ f = [i \in 1..5 |-> 0]
A == x < 7 /\ x' = x + 1 /\ f' = [f EXCEPT ![x + 1] = 1]
B == x = 7 /\ x' = 0 /\ f' = [i \in 1..5 |-> 0]
Next == A \/ B
Spec == Init /\ [][Next]_vars /\ WF_vars(A) /\ WF_vars(B)
Prop == []<>(x = 0)
====
