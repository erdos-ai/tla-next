---- MODULE AllNamedChecked ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0 /\ TLCSet("s:b", 1) /\ TLCSet("s:a", 5)
Next == x' = (x + 1) % 3 /\ TLCSet("s:a", TLCGet("s:a") + x)
Inv == PrintT(<<x, DOMAIN TLCGet("all:named"), TLCGet("all:named")["s:a"]>>)
====
