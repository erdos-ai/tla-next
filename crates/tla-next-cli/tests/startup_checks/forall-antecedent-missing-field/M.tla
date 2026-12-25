---- MODULE M ----
EXTENDS Integers
VARIABLES msgs, x
Init == msgs = {[t |-> "a", n |-> i] : i \in 1..12} /\ x = 1
Next == x < 3 /\ x' = x + 1 /\ msgs' = msgs \cup {[t |-> "c", v |-> x]}
Inv == \A m \in msgs : m.t = "a" /\ m.n > x => m.n # x
Bad == \A m \in msgs : m.t = "c" /\ m.n > x => m.n # x
====
