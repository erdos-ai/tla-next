---- MODULE LevelView ----
EXTENDS Naturals, TLC
VARIABLES x
Init == x = 0
Next == x' = (x + 1) % 3
View == <<TLCGet("level") % 4, x>>
Inv == TLCGet("level") < 9
====
