---- MODULE M ----
EXTENDS Naturals
VARIABLES x, f
vars == <<x, f>>
Init == x = 0 /\ f = [i \in 1..2 |-> 0]
A == x' = (x + 1) % 4 /\ f' = [f EXCEPT ![x] = 0]
B == x' = (x + 1) % 4 /\ f' = f
Next == \/ x \in 1..2 /\ (A \/ B)
        \/ x \notin 1..2 /\ B
Spec == Init /\ [][Next]_vars /\ SF_vars(A) /\ WF_vars(Next)
Prop == []<>(x = 0)
====
