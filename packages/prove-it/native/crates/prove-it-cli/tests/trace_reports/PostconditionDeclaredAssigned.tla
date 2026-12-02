---- MODULE PostconditionDeclaredAssigned ----
EXTENDS Naturals
CONSTANT c
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Holds == x \in Nat
P(a) == a
A == [y |-> x]
====
