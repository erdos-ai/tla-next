---- MODULE Compound ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' = x
F(p) ==
    Len(p) = 2
Inv == F(<<1, 2>>)
====
