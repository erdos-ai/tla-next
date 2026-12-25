---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Base == [i \in 1..2 |-> 0]
Failing == [Base EXCEPT ![1] = "a" + 1]
AlsoFailing == Failing[1] + 1
Deep == [[Base EXCEPT ![4] = 2] EXCEPT ![1] = 1 \div 0]
Init == x = 0
Next == \/ \E i \in 1..2 : x < 4 /\ x' = x + i
        \/ x > 9 /\ x' = Failing[1]
Inv == x < 4
====
