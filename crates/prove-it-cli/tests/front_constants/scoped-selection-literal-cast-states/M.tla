---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..9
Next == x < 2 /\ x' = x + 1
P == 2
Q == TRUE
====
