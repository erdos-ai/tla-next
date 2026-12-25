---- MODULE M ----
EXTENDS Integers, TLC
ASSUME PrintT(UNION {{i, i + 1} : i \in 1..12} = 1..13)
ASSUME PrintT(UNION ({{i} : i \in 1..12} \cup {{5, "a"}}))
====
