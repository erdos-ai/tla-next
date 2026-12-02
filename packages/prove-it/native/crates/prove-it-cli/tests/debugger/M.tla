---- MODULE M ----
EXTENDS Naturals
VARIABLE x
CONSTANT Limit
Init == x = 0
Next == x < 2 /\ x' = x + 1
Within(v) ==
    v < Limit
Inv == Within(x)
====
