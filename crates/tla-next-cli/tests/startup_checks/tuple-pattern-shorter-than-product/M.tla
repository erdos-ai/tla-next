---- MODULE M ----
EXTENDS Naturals, FiniteSets, TLC
S == 1..2
ASSUME Cardinality([1..3 -> S]) = 8
ASSUME PrintT({<<a, b>> \in S \X S \X S : a = b})
====
