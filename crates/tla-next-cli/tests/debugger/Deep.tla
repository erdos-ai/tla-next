---- MODULE Deep ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
F[k \in 0..60] ==
    LET G(a) ==
        IF k = 0
        THEN x + 1
        ELSE 1 + F[k - 1]
    IN G(Cardinality((SUBSET (k..(k + 14))) \ {{}}))
Init == x = 0 /\ y = 0
Next == x < 1 /\ x' = 1 /\ y' = F[60]
====
