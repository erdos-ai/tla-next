---- MODULE AllRegistersBuilt ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0 /\ TLCSet("s:x", {x})
Next == x < 2 /\ x' = x + 1 /\ TLCSet("s:x", x'..x')
Inv == PrintT(<<x, TLCGet("s:x"), TLCGetOrDefault("s:y", 1..1)>>)
Post == PrintT(TLCGet("all:named"))
ASSUME /\ TLCSet("s:a", 2..2) /\ TLCSet("s:c", {2, 3}) /\ TLCSet("s:b", [b |-> 1..2, a |-> {1}])
       /\ TLCSet(1, {1}) /\ TLCSet(2, 1..1)
       /\ PrintT(TLCGet("all:named")) /\ PrintT(TLCGet("all")) /\ PrintT(TLCGet("s:b"))
====
