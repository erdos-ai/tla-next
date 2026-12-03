---- MODULE CardinalityTupleUnsortableSets ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = x
ASSUME Cardinality(<<{"b", 2}, {1, "a"}>>) = 1
====
