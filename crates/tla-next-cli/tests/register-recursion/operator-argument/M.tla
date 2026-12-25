---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, FiniteSets
VARIABLE x
RECURSIVE A(_, _)
A(F(_), n) == IF n = 0 THEN F(0) ELSE A(F, n - 1)
G(z) == TLCGet(1) + z
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(1, x + 1)
Inv == A(G, 2) < 3
====
