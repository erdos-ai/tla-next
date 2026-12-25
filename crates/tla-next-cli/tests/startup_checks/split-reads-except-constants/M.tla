---- MODULE M ----
EXTENDS Integers, TLC
CONSTANT P
VARIABLES x, y
Base == [i \in 1..2 |-> 0]
Warned == [Base EXCEPT ![3] = 1]
Bumped == [Base EXCEPT ![1] = 2]
Unread == [i \in 1..5 |-> [Base EXCEPT ![2] = i]]
Procs == DOMAIN [Base EXCEPT ![2] = 5]
Nested == {Bumped[i] : i \in DOMAIN Bumped}
Init == x = 0 /\ y = 0
Step(p) == x < 3 /\ x' = x + p /\ y' = Bumped[p]
Next == \/ \E p \in P : Step(p)
        \/ LET Q == Nested IN \E q \in {n \in Q : n > 0} : x = 3 /\ x' = q + 3 /\ UNCHANGED y
        \/ \E w \in DOMAIN Warned : x = 5 /\ x' = x + w /\ y' = Unread[1][2]
Inv == x < 7
====
