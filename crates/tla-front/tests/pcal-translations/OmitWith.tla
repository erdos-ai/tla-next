---- MODULE OmitWith ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm OmitWith
variables x = 0;
begin
  while TRUE do
    with i \in 1..3 do
      either x := x + i or x := x - i end either;
    end with;
  end while;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "4a7577f" /\ chksum(tla) = "a9f0d126")
VARIABLE x

vars == << x >>

Init == (* Global variables *)
        /\ x = 0

Next == \E i \in 1..3:
          \/ /\ x' = x + i
          \/ /\ x' = x - i

Spec == Init /\ [][Next]_vars

\* END TRANSLATION 
====
