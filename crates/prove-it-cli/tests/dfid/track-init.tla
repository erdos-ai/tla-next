---- MODULE M ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0 /\ _Track(x = 0, "zero")
Next == x' = 2
====
