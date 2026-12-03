---- MODULE Either ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Either
variables x = 0, y = 0, longname = 0, w = 0;
begin
A: either x := 1; y := 2;
   or longname := 3;
   or skip;
   or w := 1; x := 2; y := 3;
   end either;
B: either x := 5 or y := 6 end either;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "d29034b0" /\ chksum(tla) = "b6307255")
VARIABLES pc, x, y, longname, w

vars == << pc, x, y, longname, w >>

Init == (* Global variables *)
        /\ x = 0
        /\ y = 0
        /\ longname = 0
        /\ w = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ \/ /\ x' = 1
           /\ y' = 2
           /\ UNCHANGED <<longname, w>>
        \/ /\ longname' = 3
           /\ UNCHANGED <<x, y, w>>
        \/ /\ TRUE
           /\ UNCHANGED <<x, y, longname, w>>
        \/ /\ w' = 1
           /\ x' = 2
           /\ y' = 3
           /\ UNCHANGED longname
     /\ pc' = "B"

B == /\ pc = "B"
     /\ \/ /\ x' = 5
           /\ y' = y
        \/ /\ y' = 6
           /\ x' = x
     /\ pc' = "Done"
     /\ UNCHANGED << longname, w >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
