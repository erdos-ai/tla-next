---- MODULE Marks ----
EXTENDS Naturals, Sequences
VARIABLES x, y, z
G(i) ==
    i + 0
Init == x = 0 /\ y = <<>> /\ z = 0
Next == /\ x < 3
        /\ x' = x + 1
        /\ y' = <<x + 5000, x + 6000>>
        /\ z' = [i \in 1..2 |-> IF i = 1 THEN x + 5000 ELSE x + 6000][G(1)]
====
