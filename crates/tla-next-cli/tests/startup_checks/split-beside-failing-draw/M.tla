---- MODULE M ----
EXTENDS Integers, TLC, Sequences, FiniteSets, Randomization
VARIABLE x
Base == [i \in 1..2 |-> 0]
R == RandomElement(1..1000) + "a"
W == [Base EXCEPT ![1] = R]
Init == x = 0
Next == \E n \in {RandomElement(1..1000)} : x = 0 /\ x' = n
Inv == x = 0
====
