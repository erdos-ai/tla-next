---- MODULE Built ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, q
H(b) ==
    x + 1
G(a) ==
    H(<<x, 1>>)
Init == x = 0 /\ q = <<5, 6>>
Next == /\ x < 1
        /\ q' = q
        /\ x' = G(1 :> x + 5 @@ 2 :> 6)
====
