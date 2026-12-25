---- MODULE M ----
EXTENDS Naturals, FiniteSets, TLC
S == 1..3
F == [1..2 -> S]
R == {<<a, b>> \in S \X S : a < b}
ASSUME Cardinality(F) = 9
ASSUME PrintT({<<a, b>> \in S \X S : a = b})
ASSUME PrintT({a + b : <<a, b>> \in (S \X S) \cap R})
ASSUME PrintT([<<a, b>> \in (S \X S) \ R |-> a - b])
ASSUME \A <<a, b>> \in S \X S, <<c, d>> \in R \cup (S \X S) : a + d < 7
ASSUME \E <<a, b>> \in {p \in S \X S : p[1] = 3} : a = b
====
