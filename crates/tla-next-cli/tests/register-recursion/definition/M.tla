---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, FiniteSets
VARIABLE x
RECURSIVE S(_)
S(n) == IF n = 0 THEN TLCGet(1) ELSE S(n - 1)
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(1, x + 1)
C == S(2)
Inv == C < 3
====
