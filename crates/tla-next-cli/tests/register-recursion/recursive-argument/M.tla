---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Max(a, b) == IF a > b THEN a ELSE b
RECURSIVE MaxReg(_)
MaxReg(n) == IF n = 0 THEN 0 ELSE Max(TLCGet(n), MaxReg(n - 1))
Init == x = 0 /\ \A i \in 1..60 : TLCSet(i, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(30, x + 1)
Inv == MaxReg(60) < 4
====
