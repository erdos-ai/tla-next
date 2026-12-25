---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, FiniteSets
VARIABLE x
f[n \in 0..3] == IF n = 0 THEN TLCGet(1) ELSE f[n - 1]
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(1, x + 1)
Inv == \A g \in {f} : g[2] < 3
====
