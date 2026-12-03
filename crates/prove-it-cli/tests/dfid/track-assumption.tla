---- MODULE M ----
EXTENDS Naturals, _Possible
ASSUME _Track(TRUE, "alpha")
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3 /\ _Track(x = 0, "zero")

====
