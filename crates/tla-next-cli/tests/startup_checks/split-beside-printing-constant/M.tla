---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Base == [i \in 1..2 |-> 0]
Shown == PrintT("shown") /\ [Base EXCEPT ![1] = 3][1] = 3
Picked == RandomElement(1..1)
Unread == [Base EXCEPT ![2] = 4]
Limit == [Base EXCEPT ![2] = 2][2]
Init == x = 0
Step(n) == x < n /\ x' = x + 1
Reset == x = Limit /\ x' = 0
Next == Step(Limit) \/ Reset
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == []<>(x = Limit)
====
