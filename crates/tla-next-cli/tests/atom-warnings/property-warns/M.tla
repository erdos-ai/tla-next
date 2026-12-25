---- MODULE M ----
EXTENDS Naturals
VARIABLES x, f
Init == x = 0 /\ f = [i \in 1..2 |-> 0]
Next == x' = (x + 1) % 4 /\ f' = [f EXCEPT ![1] = x]
Spec == Init /\ [][Next]_<<x, f>> /\ WF_<<x, f>>(Next)
Prop == []<>([f EXCEPT ![x] = 1] # f)
====
