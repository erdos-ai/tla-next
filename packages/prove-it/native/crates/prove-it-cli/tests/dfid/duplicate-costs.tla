---- MODULE M ----
EXTENDS Naturals, FiniteSets
VARIABLES x, s
Init == x = 0 /\ s = {}
A == x = 0 /\ x' = 1 /\ s' = {x+1, x+2}
B == x = 0 /\ x' = 1 /\ s' = {x+1, x+2}
C == x = 1 /\ x' = Cardinality({t \in s : t > 0}) /\ UNCHANGED s
D == x = 2 /\ UNCHANGED <<x, s>>
Next == A \/ B \/ C \/ D
====
