---- MODULE Proofs ----
EXTENDS Naturals
LEMMA Simple == \A n \in Nat : n + 0 = n
<1>1. TAKE n \in Nat
<1>2. n + 0 = n
  BY DEF Nat
<1>3. QED
  BY <1>1, <1>2

THEOREM Other == ASSUME NEW S, NEW T
                 PROVE  S \cap T \subseteq S
  OBVIOUS
====
