---- MODULE Mixed ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm Mixed
variables q = <<>>, n = 0, done = FALSE;
begin
Loop:
  while n < 3 do
    either
      with v \in 1..2 do q := Append(q, v) end with;
    or
      if q # <<>> then q := Tail(q) else done := TRUE end if;
    end either;
    n := n + 1;
  end while;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "180bb83f" /\ chksum(tla) = "fea834c1")
VARIABLES pc, q, n, done

vars == << pc, q, n, done >>

Init == (* Global variables *)
        /\ q = <<>>
        /\ n = 0
        /\ done = FALSE
        /\ pc = "Loop"

Loop == /\ pc = "Loop"
        /\ IF n < 3
              THEN /\ \/ /\ \E v \in 1..2:
                              q' = Append(q, v)
                         /\ done' = done
                      \/ /\ IF q # <<>>
                               THEN /\ q' = Tail(q)
                                    /\ done' = done
                               ELSE /\ done' = TRUE
                                    /\ q' = q
                   /\ n' = n + 1
                   /\ pc' = "Loop"
              ELSE /\ pc' = "Done"
                   /\ UNCHANGED << q, n, done >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == Loop
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
