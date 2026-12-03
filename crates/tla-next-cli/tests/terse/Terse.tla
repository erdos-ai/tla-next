---- MODULE Terse ----
EXTENDS Naturals, TLC
VARIABLE x
Init == /\ x = 0
        /\ PrintT(<<SUBSET {2, 1}, [u : {1}, v : {0}], (1..2) \X {3}, [{1} -> {2}], [z \in {1,2} |-> z], {4, 3}>>)
        /\ PrintT([z \in SUBSET {1} |-> z])
        /\ Print("one", SUBSET (x..1)) = SUBSET (x..1)
        /\ PrintT(ToString([z: SUBSET {x}]))
        /\ PrintT(<<SUBSET {}, {{}}>>)
        /\ PrintT([Nat -> {}])
        /\ PrintT([z \in Nat |-> 1 \div 0])
        /\ PrintT(LET small == SUBSET {x} IN small)
        /\ PrintT(<<SUBSET {x}, ToString(SUBSET {x})>>)
Order == [b |-> 1, a |-> 2]
Nested == [a: SUBSET {[a |-> 3, b |-> 2]}, b: {1}]
Next == /\ PrintT(ToString(Nested)) /\ x' = x
====
