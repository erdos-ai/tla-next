---- MODULE M ----
EXTENDS Naturals
VARIABLES x, f
vars == <<x, f>>
Init == x = 0 /\ f = 0
Next == x' = (x + 1) % 3 /\ UNCHANGED f
C == x' = 2 /\ f' = 1 /\ UNCHANGED f
Spec == Init /\ [][Next]_vars /\ WF_vars(Next) /\ WF_vars(C)
Prop == []<>(x = 0)
====
