---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, FiniteSets
VARIABLE x
RECURSIVE T(_, _, _, _, _, _)
T(n, f, a, b, c, d) == IF n = 0 THEN f[1] + TLCGet(1) ELSE IF T(n - 1, [f EXCEPT ![1] = @], a, b, c, d) = 0 THEN 0 ELSE T(n - 1, f, a, b, c, d)
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(1, x + 1)
Inv == T(3, <<0, 0>>, 0, 0, 0, 0) < 3
====
