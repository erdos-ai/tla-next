---- MODULE M ----
EXTENDS Naturals, FiniteSets, TLC
S == 1..2
F == {f \in [1..2 -> S] : TRUE}
G == {[i \in 1..2 |-> a] : a \in S}
ASSUME Cardinality(F) = 4
ASSUME PrintT({a + b : <<a, b>> \in (S \X S) \cap G})
====
