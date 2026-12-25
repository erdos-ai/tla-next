---- MODULE Viewed ----
EXTENDS Naturals
VARIABLE x

ASSUME FALSE

Init == x = 0
Next == x < 3 /\ x' = x + 1
View == x
====
