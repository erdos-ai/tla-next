---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE at

Told[i \in 0..2] == IF i = 0 THEN PrintT(<<"told", at>>) ELSE Told[i - 1]
Quiet[i \in 0..4] == IF i = 0 THEN 0 ELSE Quiet[i - 1] + i

Init == at = 0
Next == at' = at + 1
Low == at < 3

Shown == [at |-> at, told |-> Told[1] /\ Told[1], quiet |-> Quiet[at] + Quiet[at + 1]]
====
