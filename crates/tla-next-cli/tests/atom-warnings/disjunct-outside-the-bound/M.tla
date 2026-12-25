---- MODULE M ----
EXTENDS Naturals
CONSTANT P
VARIABLES x, f
vars == <<x, f>>
Init == x = 0 /\ f = [i \in 1..2 |-> 0]
A(p) == x' = (x + p) % 4 /\ f' = [f EXCEPT ![p] = x]
Next == \E p \in P : A(p)
Spec == Init /\ [][Next]_vars /\ \A p \in 1..3 : WF_vars(A(p))
Prop == []<>(x = 0)
====
