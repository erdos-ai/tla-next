---- MODULE M ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLES m, s
P == (1..5) \X (1..5)
Init == m = [p \in P |-> IF p[1] = p[2] THEN "on" ELSE "off"] /\ s = <<>>
Next == /\ Len(s) < 3
        /\ s' = Append(s, Len(s))
        /\ \E p \in P : p[1] = Len(s) + 1 /\ p[2] = 2 /\ m' = [m EXCEPT ![p] = "none"]
Inv == /\ {i \in 0..4 : {i} \in SUBSET DOMAIN s} = 1..Len(s)
       /\ {i \in 0..6 : {<<i, i>>, <<1, 2>>} \in SUBSET DOMAIN m} = 1..5
       /\ \A i \in 0..6 : (<<i, 3>> \in DOMAIN m) <=> i \in 1..5
       /\ Cardinality({p \in (0..6) \X (0..6) : p \in DOMAIN m \cap P}) = 25
       /\ Len(s) < 3
====
