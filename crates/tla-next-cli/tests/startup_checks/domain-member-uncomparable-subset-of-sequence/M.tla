---- MODULE M ----
EXTENDS Integers, TLC
F == [p \in (1..5) \X (1..5) |-> p[1]]
ASSUME PrintT({"a"} \in SUBSET DOMAIN <<4, 5>>)
====
