---- MODULE M ----
EXTENDS Naturals
VARIABLES x, f
vars == <<x, f>>
Init == x = 0 /\ f = [i \in 1..2 |-> 0]
A == x' = (x + 1) % 4 /\ f' = [f EXCEPT ![IF x = 2 THEN 3 ELSE 1] = x]
B == x' = (x + 1) % 4 /\ f' = f
Next == A \/ B
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Prop == []<>(x = 0)
Inv == x < 3
====
