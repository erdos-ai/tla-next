---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME PrintT(ToString((<<1>> :> 1) @@ (<<>> :> 2)))
ASSUME PrintT(ToString(([a |-> 2] :> 1) @@ ([a |-> 1] :> 2)))
ASSUME PrintT(ToString((TRUE :> 1) @@ (FALSE :> 2) @@ (TRUE :> 3)))
ASSUME LET f == (<<1>> :> 1) @@ (<<>> :> 2) IN PrintT(ToString(f))
Init == x = ToString((<<1, 2>> :> 1) @@ (<<1>> :> 2))
Next == x' = x /\ PrintT(ToString((<<2>> :> x) @@ (<<1>> :> 2)))
====
