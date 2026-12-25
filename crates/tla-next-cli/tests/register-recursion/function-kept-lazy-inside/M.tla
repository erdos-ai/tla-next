---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(1, x + 1)
Inv == LET f[i \in 0..2] == [j \in 0..1 |-> IF i = 0 THEN TLCGet(1) ELSE f[i - 1][j]] IN f = f /\ TLCSet(1, 50) /\ f[1][1] < 4
====
