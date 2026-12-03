---- MODULE PickSuccessorView ----
EXTENDS Naturals, TLC, TLCExt
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ y' = y + 1
View == x
Pick == PickSuccessor(y' < 3)
Inv == PrintT(<<x, y>>)
====
