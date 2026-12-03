---- MODULE PostconditionConstantPrint ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Post == PrintT(IF TLCSet("exit", FALSE) THEN 1 ELSE 0)
====
