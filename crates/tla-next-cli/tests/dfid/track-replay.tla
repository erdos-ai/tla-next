---- MODULE M ----
EXTENDS Naturals, _Possible, TLC
VARIABLE x
Init == x \in {0, 1, 2}
Next == x' = 2
Inv == x = 0 \/ (PrintT(x) /\ _Track(x = 1, "one"))
====
