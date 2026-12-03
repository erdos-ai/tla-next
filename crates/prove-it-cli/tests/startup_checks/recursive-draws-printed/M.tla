---- MODULE M ----
EXTENDS Integers, TLC
RECURSIVE F(_), G(_)
G(n) == F(n)
F(n) == IF n > 0 THEN G(n - 1) ELSE RandomElement(1..100)
ASSUME PrintT(G(1))
ASSUME PrintT(<<F(2), 5, G(0)>>)
====
