---- MODULE Choose ----
EXTENDS Naturals
VARIABLES x, y
Init == /\ x = 0
        /\ y = 0
Next == /\ x' = x + 1
        /\ y' \in {y, y + 1}
====
