---- MODULE M ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3 /\ _Track(x = 0, "zero")

Inv == x < 2
====
