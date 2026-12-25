---- MODULE M ----
EXTENDS Integers, FiniteSets
CONSTANTS a, b, c
VARIABLES s, t, x
Init == s = {} /\ t = {} /\ x = 0
Next == /\ x < 3
        /\ x' = x + 1
        /\ s' = SUBSET (0..x)
        /\ t' = CHOOSE u \in SUBSET {"p", "q", "r", "s"} : Cardinality(u) = x + 1
Inv == x < 3
Names == CHOOSE u \in SUBSET {a, b, c} : Cardinality(u) = 2
Shown == [s |-> s, t |-> t, n |-> Names, w |-> SUBSET {{1}, {}}, e |-> CHOOSE u \in SUBSET (1..x) : 1 \in u \/ x = 0]
====
