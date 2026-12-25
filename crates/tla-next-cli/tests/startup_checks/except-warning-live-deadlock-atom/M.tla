---- MODULE M ----
EXTENDS Naturals
VARIABLE x
f == [i \in 0..4 |-> 1]
Next == (x = 5 => [f EXCEPT ![9] = 1] = f) /\ x < 5 /\ x' = x + 1
Spec == x = 0 /\ [][Next]_x
P == []<>(ENABLED (f[x] = 1 /\ x' = x + 1))
====
