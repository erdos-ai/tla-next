---- MODULE M ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS a, b, c
Node == {a, b, c}
VARIABLES at, held, n
vars == <<at, held, n>>

Pair[i \in 0..24] == IF i < 2 THEN i ELSE Pair[i - 1] + Pair[i - 2] - 1

Order[i \in 0..2] ==
    IF i = 0 THEN CHOOSE p \in Node : TRUE
    ELSE CHOOSE p \in Node : \A j \in 0..(i - 1) : p # Order[j]

IsFree[p \in Node] == \A i \in 0..2 : Order[i] = p => i # 1

Trail[i \in 0..3] == IF i = 0 THEN <<>> ELSE Append(Trail[i - 1], Order[i % 3])

Init == at = 0 /\ held = {} /\ n = 0
Move ==
    /\ at < 3
    /\ at' = at + 1
    /\ held' = held \cup {Order[(at + 1) % 3]}
    /\ n' \in {n, n + 1}
Turn == at = 3 /\ at' = 1 /\ held' = held /\ n' = n
Next == Move \/ Turn
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

View == <<at, held>>

Reaches == <>(Order[at % 3] \in held /\ IsFree[Order[at % 3]])
Settles == <>[](at = 1 + (Pair[24 - at] % 2))
Returns == []<>(at = 1 + Pair[3] /\ Len(Trail[at]) = at)
Stays == []<><<at' = at \/ ~IsFree[Order[at' % 3]]>>_vars
Holds == []<><<at' = 1>>_vars

Shown == [at |-> at, held |-> held, n |-> n, trail |-> Trail[at], pair |-> Pair[20 + at]]
====
