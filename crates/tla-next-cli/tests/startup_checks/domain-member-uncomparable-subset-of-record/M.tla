---- MODULE M ----
EXTENDS Integers, TLC
F == [p \in (1..5) \X (1..5) |-> p[1]]
ASSUME PrintT({1} \in SUBSET DOMAIN [a |-> 1, b |-> 2])
====
