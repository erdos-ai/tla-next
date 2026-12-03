---- MODULE Choice ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLES n, answer
Init == /\ n = 0 /\ answer = {}
Next == IF n < 3 THEN
          /\ answer' = CASE n = 0 -> (CHOOSE s \in SUBSET (1..(20 - n)) : s = {})
                         [] n = 1 -> (CHOOSE s \in SUBSET (1..(5 - n)) : Cardinality(s) = 2)
                         [] OTHER -> (CHOOSE s \in SUBSET (1..(5 - n)) : s = {2,3})
          /\ n' = n + 1
        ELSE UNCHANGED <<n, answer>>
Inv == CASE n \in {0,1} -> answer = {}
        [] n = 2 -> answer = {1,2}
        [] OTHER -> answer = {2,3}
====
