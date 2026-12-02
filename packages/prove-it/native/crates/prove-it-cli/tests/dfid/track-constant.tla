---- MODULE M ----
EXTENDS Naturals, _Possible
VARIABLE x
Track == _Track(TRUE, "alpha")
Init == x = 0 /\ Track
Next == x' = (x + 1) % 3
====
