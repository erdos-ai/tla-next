---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 3) /\ TLCSet(2, 0)
Init == x = 0
Next == x < 9 /\ x' = x + 1 /\ LET g[i \in 0..3] == IF i = 0 THEN TLCGet(1) ELSE g[i - 1] + 1 IN <<g>> # <<>> /\ TLCSet(2, TLCGet(2) + 1) /\ x < g[3]
Con == LET f[i \in 0..3] == IF i = 0 THEN TLCGet(1) ELSE f[i - 1] + 1 IN f # <<>> /\ TLCSet(2, TLCGet(2) + 1) /\ x < f[3]
====
