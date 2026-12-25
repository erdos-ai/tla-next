---- MODULE Ranked ----
EXTENDS Naturals, Sequences, TLC, TLCExt
VARIABLES s, t
G(a) ==
    /\ t' = TLCModelValue(s)
    /\ s' = s
Init == s = "p" \o "1" /\ t = 0
Next == t = 0 /\ G({s, "zz"})
====
