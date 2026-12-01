--------------------------- MODULE Junctions ---------------------------
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS N, Procs
VARIABLES pc, msgs, count

vars == <<pc, msgs, count>>

TypeOK == /\ pc \in [Procs -> {"idle", "busy", "done"}]
          /\ msgs \subseteq [from : Procs, val : 0..N]
          /\ count \in Nat

Init == /\ pc = [p \in Procs |-> "idle"]
        /\ msgs = {}
        /\ count = 0

Start(p) == /\ pc[p] = "idle"
            /\ pc' = [pc EXCEPT ![p] = "busy"]
            /\ UNCHANGED <<msgs, count>>

Send(p) ==
  /\ pc[p] = "busy"
  /\ \E v \in 0..N :
        /\ msgs' = msgs \cup {[from |-> p, val |-> v]}
        /\ count' = count + 1
  /\ pc' = [pc EXCEPT ![p] = "done"]

Next == \E p \in Procs : Start(p) \/ Send(p)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
-----------------------------------------------------------------------------
Max(S) == CHOOSE m \in S : \A s \in S : m >= s

Sign(i) == IF i > 0 THEN 1
           ELSE IF i < 0 THEN -1
                ELSE 0

Kind(i) == CASE i = 0 -> "zero"
             [] i > 0 -> "pos"
             [] OTHER -> "neg"

Sum(f) == LET D == DOMAIN f
              Go[S \in SUBSET D] == IF S = {} THEN 0
                                    ELSE LET d == CHOOSE d \in S : TRUE
                                         IN  f[d] + Go[S \ {d}]
          IN  Go[D]

THEOREM Spec => []TypeOK
=============================================================================
