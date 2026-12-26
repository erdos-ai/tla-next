---- MODULE M ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES at, on, who
vars == <<at, on, who>>

Sum[i \in 0..3] == IF i = 0 THEN at ELSE Sum[i - 1] + i
Later[i \in 0..3] == IF i = 0 THEN at' ELSE Later[i - 1] + i
Flat[i \in 0..3] == IF i = 0 THEN 0 ELSE Flat[i - 1] + i

Init == at = 0 /\ on = FALSE /\ who \in {a, b}
Next == at' = (at + 1) % 3 /\ on' = ~on /\ UNCHANGED who
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

Perms == Permutations({a, b})

Low == []<>(Sum[3] = Flat[3])
High == <>[](Sum[3] > Flat[3])
Step == []<><<Later[3] = Flat[3] + 2>>_vars
Never == []<><<Later[3] = Flat[2]>>_vars
====
