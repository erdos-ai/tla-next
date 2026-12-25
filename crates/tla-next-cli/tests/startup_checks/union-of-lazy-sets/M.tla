---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC
S == {{i, i + 1} : i \in 1..10}
ASSUME PrintT(UNION {SUBSET {i, i + 1} : i \in 1..10})
ASSUME PrintT(Cardinality(UNION {[{i} -> 0..1] : i \in 1..10}))
ASSUME Cardinality((UNION {SUBSET s : s \in S}) \cap SUBSET (1..11)) = 22
ASSUME PrintT((UNION {[1..1 -> {i}] : i \in 1..10}) \cup {<<20>>})
====
