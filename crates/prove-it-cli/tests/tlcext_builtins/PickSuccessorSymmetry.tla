---- MODULE PickSuccessorSymmetry ----
EXTENDS Naturals, TLC, TLCExt, FiniteSets
CONSTANTS a, b
VARIABLES s, n
Init == s = {} /\ n = 0
Next == \E p \in {a, b} : s' = {p} /\ n' = (n + 1) % 2
Sym == Permutations({a, b})
Pick == PickSuccessor(n' = 0 \/ s = {})
Inv == PrintT(<<s, n>>)
====
