---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == PrintT(<<x, TLCEval(TLCGet("level")), TLCEval(IF FALSE THEN x ELSE TLCGet("level"))>>)
Bound == \A i \in {1} : PrintT(<<"bound", x, TLCEval(TLCGet("level"))>>)
====
