---- MODULE M ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
S == 1..3
F == [1..2 -> S]
Pairs == {<<a, b>> \in S \X S : a # b}
Init == Cardinality(F) = 9 /\ \E <<a, b>> \in S \X S : x = a /\ y = b /\ a < b
Next == \E <<a, b>> \in Pairs \ {<<1, 2>>}, <<c, d>> \in Pairs \cup (S \X {1}) :
          x = a /\ y = c /\ x' = b /\ y' = d
====
