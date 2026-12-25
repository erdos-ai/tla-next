---- MODULE M ----
EXTENDS Integers, TLC
ASSUME PrintT(UNION {{1}, {2, 3}, {4, 5, 6}, 7})
====
