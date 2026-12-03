---- MODULE Count ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Count
variables i = 0, total = 0;
begin
Loop:
  while i < 10 do
    total := total + i;
    i := i + 1;
  end while;
Finish:
  assert total = 45;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "3bf21198" /\ chksum(tla) = "d92a170e")
VARIABLES pc, i, total

vars == << pc, i, total >>

Init == (* Global variables *)
        /\ i = 0
        /\ total = 0
        /\ pc = "Loop"

Loop == /\ pc = "Loop"
        /\ IF i < 10
              THEN /\ total' = total + i
                   /\ i' = i + 1
                   /\ pc' = "Loop"
              ELSE /\ pc' = "Finish"
                   /\ UNCHANGED << i, total >>

Finish == /\ pc = "Finish"
          /\ Assert(total = 45, "Failure of assertion at line 12, column 3.")
          /\ pc' = "Done"
          /\ UNCHANGED << i, total >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == Loop \/ Finish
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
