---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 1
Next == x' = IF x < 9 THEN x + 1 ELSE x
Spec == Init /\ [][Next]_x
P == [](x > 1 => [](x > 2))
Early == x = 2
Late == x = 6
Post ==
    /\ PrintT(<<TLCGet("generated"), TLCGet("distinct"), TLCGet("queue"), TLCGet("diameter")>>)
    /\ PrintT(TLCGet("stats").distinct)
====
