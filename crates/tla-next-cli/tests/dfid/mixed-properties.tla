---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x < 2 THEN x + 1 ELSE x
Bound == x <= 2
Combined == (x = 0) /\ [](x <= 2) /\ [][x' <= 2]_x /\ [][x' = x + 1]_x
====
