---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Bound == x = 0
Override == TRUE
Always == PrintT("evaluated")
====
