---- MODULE M ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0
Next == x' = 2
Con == _Track(x = 0, "zero")
====
