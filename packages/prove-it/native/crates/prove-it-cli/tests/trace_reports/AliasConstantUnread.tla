---- MODULE AliasConstantUnread ----
EXTENDS Naturals
CONSTANT k
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 2
====
