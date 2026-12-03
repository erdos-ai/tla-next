---- MODULE AssertEqEnabledFirst ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
A == \E i \in {1, 2, 3} : x' = i /\ (AssertEq(i, 2) \/ i = 2)
Next == x < 2 /\ x' = x + 1
Inv == ENABLED A
====
