---- MODULE M ----
EXTENDS Integers, FiniteSets
CONSTANTS a, b
VARIABLES x, u
Mixed == {{a}, {b, 1}, {2, 3}, {a, 2}, {}}
Init == x = 0 /\ u = {}
Next == /\ x < 4
        /\ x' = x + 1
        /\ u' = UNION {{<<i, j>> : j \in 1..i} : i \in x..x + 3}
Inv == /\ UNION {{i, i + 1, 2 * i} : i \in 1..9} = 1..10 \cup {12, 14, 16, 18}
       /\ UNION Mixed = {a, b, 1, 2, 3}
       /\ UNION {SUBSET {i, 7} : i \in 1..3} = {{}, {1}, {2}, {3}, {7}, {1, 7}, {2, 7}, {3, 7}}
       /\ Cardinality(UNION {(SUBSET (i..5)) \ {{}} : i \in 1..4}) = 31
       /\ x < 4
====
