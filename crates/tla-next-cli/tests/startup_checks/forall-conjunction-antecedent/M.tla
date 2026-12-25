---- MODULE M ----
EXTENDS Integers
VARIABLES msgs, x
M(i) == [t |-> IF i % 4 = 0 THEN "a" ELSE "b", n |-> i, v |-> i % 3]
Init == msgs = {M(i) : i \in 1..20} /\ x = 1
Next == x < 5 /\ x' = x + 1 /\ msgs' = msgs \cup {M(20 + x), [t |-> "a", n |-> 40 + x, v |-> x]}
Inv == /\ \A m \in msgs : m.t = "a" /\ m.v = 2 /\ m.n > 3 => m.n # 43
       /\ \A m \in msgs : (m.t = "b" /\ m.v = 1) => m.n # 44
====
