---- MODULE Multi ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Multi
variables s = {1, 2}, t = 0;
begin
A: t := CHOOSE e \in s : e > 1;
B: s := s \union {t,
                  t + 1};
   assert \A e \in s : e > 0 /\ e < 100 /\ e # 50 /\ e # 51 /\ e # 52 /\ e # 53;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "de3d5870" /\ chksum(tla) = "f426ee64")
VARIABLES pc, s, t

vars == << pc, s, t >>

Init == (* Global variables *)
        /\ s = {1, 2}
        /\ t = 0
        /\ pc = "A"

A == /\ pc = "A"
     /\ t' = (CHOOSE e \in s : e > 1)
     /\ pc' = "B"
     /\ s' = s

B == /\ pc = "B"
     /\ s' = (s \union {t,
                        t + 1})
     /\ Assert(\A e \in s' : e > 0 /\ e < 100 /\ e # 50 /\ e # 51 /\ e # 52 /\ e # 53, 
               "Failure of assertion at line 9, column 4.")
     /\ pc' = "Done"
     /\ t' = t

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == A \/ B
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
