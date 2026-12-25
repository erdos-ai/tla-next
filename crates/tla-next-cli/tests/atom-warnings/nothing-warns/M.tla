---- MODULE M ----
EXTENDS Naturals
VARIABLES x, f
vars == <<x, f>>
Init == x = 0 /\ f = [i \in 1..2 |-> 0]
Next == \E s \in 1..2 : x' = (x + s) % 50 /\ f' = [f EXCEPT ![s] = x]
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Prop == []<>(x < 3)
====
