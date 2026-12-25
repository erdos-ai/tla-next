---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, FiniteSets
VARIABLE x
RECURSIVE S(_, _)
S(n, f) == IF n = 0 THEN f[1] + TLCGet(1) ELSE S(n - 1, [f EXCEPT ![1] = @])
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(1, x + 1)
Inv == S(2, <<0, 0>>) < 3
====
