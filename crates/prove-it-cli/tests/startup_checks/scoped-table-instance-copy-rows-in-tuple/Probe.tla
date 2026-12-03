---- MODULE Probe ----
EXTENDS TLC, Integers
INSTANCE Base WITH C <- 7
B == 3
K == 0
ASSUME PrintT(<<K, 1>>)
====
