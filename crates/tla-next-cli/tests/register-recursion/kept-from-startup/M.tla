---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Read(F(_), k) == F(k)
f[i \in 0..2] == IF i = 0 THEN Read(TLCGet, 1) ELSE f[i - 1] + 1
g == LET h[i \in 0..2] == IF i = 0 THEN Read(TLCGet, 1) ELSE h[i - 1] + 1 IN h
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 3 /\ x' = x + 1 /\ TLCSet(1, x + 1)
Inv == (x < 2 \/ f = f) /\ f[0] < 3 /\ g[0] < 3
====
