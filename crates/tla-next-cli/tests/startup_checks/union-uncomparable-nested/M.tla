---- MODULE M ----
EXTENDS Integers, TLC
ASSUME PrintT(UNION {{{1}}, {{2}, {3}}, {{"a"}, {1, 2}, {4}}})
====
