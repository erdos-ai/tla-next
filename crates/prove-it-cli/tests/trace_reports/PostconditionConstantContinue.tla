---- MODULE PostconditionConstantContinue ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x # 1
Missing == x = 3
Post == FALSE
====
