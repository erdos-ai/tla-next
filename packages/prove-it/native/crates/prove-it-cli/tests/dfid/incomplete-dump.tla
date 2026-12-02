---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Step == x < 2 /\ x' = x + 1 /\ y' = x
Partial == x = 2 /\ x' = x + 1
Next == Step \/ Partial
====
