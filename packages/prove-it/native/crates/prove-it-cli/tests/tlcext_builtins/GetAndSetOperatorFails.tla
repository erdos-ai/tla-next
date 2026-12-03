---- MODULE GetAndSetOperatorFails ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Op(a, b) == a \div b
Next == x < 2 /\ x' = x + 1 /\ TLCGetAndSet(3, Op, 0, 5) = 5
====
