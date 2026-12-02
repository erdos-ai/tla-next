---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = TLCGet("level")
Next == x' = IF TLCGet("level") < 3 THEN TLCGet("level")' ELSE x
Inv == x = 0 \/ x = TLCGet("level")
====
