---- MODULE GetAndSetConstantReread ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
C == TLCGetAndSet(3, LAMBDA a, b : a + b, 1, 0)
Inv == C = C
Init == x = 0
Next == x' = (x + 1) % 2
====
