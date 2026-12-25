---- MODULE M ----
EXTENDS Integers, TLC
ASSUME PrintT(UNION {{1}, {2, 3}, {"a", "b", "c"}})
====
