---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = CHOOSE <<u, v>> \in SUBSET (1..2) : u = v
Inv == x < 9
====
