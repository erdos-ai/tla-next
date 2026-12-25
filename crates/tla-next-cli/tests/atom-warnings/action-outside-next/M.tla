---- MODULE M ----
EXTENDS Naturals
VARIABLES x, f
Init == x = 0 /\ f = [i \in 1..2 |-> 0]
Next == x' = (x + 1) % 4 /\ f' = f
Other == x > 2 /\ x' = 0 /\ f' = [f EXCEPT ![x] = 0]
Spec == Init /\ [][Next]_<<x, f>> /\ WF_<<x, f>>(Next) /\ WF_<<x, f>>(Other)
Prop == []<>(x = 0)
====
