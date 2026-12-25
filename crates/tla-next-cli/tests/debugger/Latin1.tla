---- MODULE Latin1 ----
EXTENDS Naturals, Latin1Base
\* café
VARIABLE x
CONSTANT Limit
S == {1, 2}
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < Limit
====
