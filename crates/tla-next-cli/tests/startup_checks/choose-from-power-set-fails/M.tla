---- MODULE M ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x = Cardinality(CHOOSE u \in SUBSET (1..4) : Cardinality(u) = x \/ (x > 1 /\ 9 \in u))
Inv == x < 9
====
