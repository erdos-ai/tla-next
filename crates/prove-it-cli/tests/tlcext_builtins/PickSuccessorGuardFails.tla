---- MODULE PickSuccessorGuardFails ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Pick == PickSuccessor(x' \div x = 1)
====
