---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, FiniteSets
VARIABLE x
f[n \in 0..3] == [m \in 0..1 |-> IF n = 0 THEN TLCGet(1) ELSE f[n - 1][m]]
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(1, x + 1)
Inv == f[2][1] < 3
====
