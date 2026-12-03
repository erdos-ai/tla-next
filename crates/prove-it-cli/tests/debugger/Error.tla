---- MODULE Error ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == 1 \div (1 - x) > 0
====
