---- MODULE M ----
EXTENDS Integers, TLC
ASSUME PrintT(UNION {{[p |-> 1]}, {[p |-> "a"]}, {[q |-> 1], [p |-> 2]}})
====
