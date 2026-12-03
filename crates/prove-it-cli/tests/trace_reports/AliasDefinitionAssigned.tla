---- MODULE AliasDefinitionAssigned ----
EXTENDS Naturals
CONSTANT c
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Holds == x \in Nat
P(a) == a
A == [y |-> x]
====
