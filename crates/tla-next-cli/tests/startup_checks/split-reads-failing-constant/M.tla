---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Base == [i \in 1..2 |-> 0]
Failing == [Base EXCEPT ![1] = "a" + 1]
Init == x = 0
Next == \/ x = 5 /\ x' = x + 1
        \/ \E i \in DOMAIN Failing : x = 0 /\ x' = i
====
