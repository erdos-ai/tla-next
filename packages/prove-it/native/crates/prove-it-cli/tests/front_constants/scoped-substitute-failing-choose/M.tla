---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
I == INSTANCE Inner WITH y <- x
E == CHOOSE z \in {} : TRUE
Inv == I!IInv
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
====
