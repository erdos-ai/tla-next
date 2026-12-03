---- MODULE Spec ----
f == [i \in {1} |-> i]
x ==     [f EXCEPT ![1] = 1, ! = 2]
====
