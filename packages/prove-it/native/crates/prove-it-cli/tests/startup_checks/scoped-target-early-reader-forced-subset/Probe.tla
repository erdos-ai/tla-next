---- MODULE Probe ----
EXTENDS Integers, Sequences, FiniteSets, TLC
A == {2}
Before == {v \in SUBSET {1, 2}: v \subseteq A}
Mid == Cardinality(Before)
K == 0
L == 0
ASSUME PrintT(<<Before, A>>)
====
