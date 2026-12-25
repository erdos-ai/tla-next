---- MODULE M ----
EXTENDS Naturals, FiniteSets, TLC
S == 1..2
ASSUME PrintT({a + b : <<a, b>> \in (S \X S) \cup [1..2 -> S]})
====
