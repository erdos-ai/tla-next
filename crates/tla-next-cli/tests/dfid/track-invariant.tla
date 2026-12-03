---- MODULE M ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0
Next == x' = 2
Inv == _Track(x = 1, "one")
====
