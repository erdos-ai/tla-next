---- MODULE M ----
EXTENDS Integers, TLC
D == [a |-> 0, zz |-> 0]
ASSUME PrintT({[zz |-> 1, a |-> 2], 3})
====
