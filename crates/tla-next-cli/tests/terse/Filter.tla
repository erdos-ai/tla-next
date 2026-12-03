---- MODULE Filter ----
EXTENDS Naturals, TLC
VARIABLES n, x
Init == /\ n = 0 /\ x = {s \in SUBSET {n} : s # {}}
Next == /\ n < 2 /\ n' = n + 1 /\ x' = {s \in SUBSET {n'} : s # {}}
Inv == n < 2
====
