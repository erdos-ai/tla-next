---- MODULE Local ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv ==
    LET Bump(y) == x + y
    IN  Bump(1) = 1
====
