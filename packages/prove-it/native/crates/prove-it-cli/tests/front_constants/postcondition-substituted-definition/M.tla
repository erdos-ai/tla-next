---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
C == x < 10
D == {1} = {1}
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
====
