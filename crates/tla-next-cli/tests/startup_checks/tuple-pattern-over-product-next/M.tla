---- MODULE M ----
EXTENDS Naturals, FiniteSets
VARIABLES x
S == 1..2
F == [1..2 -> S]
Init == x = 0
Next == /\ x < 3
        /\ Cardinality(F) = 4
        /\ x' = x + Cardinality({f[1] : f \in F}) + Cardinality({<<s, t>> \in S \X S : s = t}) - 3
Inv == \A <<a, b>> \in S \X S : a + b < x + 5
====
