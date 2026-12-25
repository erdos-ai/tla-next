---- MODULE Made ----
EXTENDS Naturals, Sequences, TLC
VARIABLES s, t
G(a) ==
    /\ t' = ToString(t + 70 + 1)
    /\ s' = s
Init == s = "7" /\ t = 0
Next == t = 0 /\ G({s \o "1", "zz"})
====
