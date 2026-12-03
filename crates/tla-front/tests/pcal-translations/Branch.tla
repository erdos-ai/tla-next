---- MODULE Branch ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Branch
variables x = 0, y = 0, zzzzzz = 0;
begin
A: if x = 0 then
     x := 1;
     y := 2;
   elsif y = 1 then
     zzzzzz := 3;
   else
     skip;
   end if;
B: if x > y then x := y; end if;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "49db5457" /\ chksum(tla) = "5467d9bb")
VARIABLES pc, x, y, zzzzzz

vars == << pc, x, y, zzzzzz >>

Init == (* Global variables *)
        /\ x = 0
        /\ y = 0
        /\ zzzzzz = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ IF x = 0
           THEN /\ x' = 1
                /\ y' = 2
                /\ UNCHANGED zzzzzz
           ELSE /\ IF y = 1
                      THEN /\ zzzzzz' = 3
                      ELSE /\ TRUE
                           /\ UNCHANGED zzzzzz
                /\ UNCHANGED << x, y >>
     /\ pc' = "B"

B == /\ pc = "B"
     /\ IF x > y
           THEN /\ x' = y
           ELSE /\ TRUE
                /\ x' = x
     /\ pc' = "Done"
     /\ UNCHANGED << y, zzzzzz >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
