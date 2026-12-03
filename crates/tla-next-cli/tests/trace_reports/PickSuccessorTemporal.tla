---- MODULE PickSuccessorTemporal ----
EXTENDS Naturals, TLC, TLCExt
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ y' = (y + 1) % 3
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Pick == PickSuccessor(x' # 0)
Live == []<>(x = 0)
Safe == [](x < 3)
Act == [][x' # x]_vars
Bad == <>(y = 5)
====
