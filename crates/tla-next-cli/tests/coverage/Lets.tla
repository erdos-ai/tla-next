---- MODULE Lets ----
EXTENDS Naturals
VARIABLE x

Init == x = 0

Of8 == x = 0 /\ x' =
  LET alpha == \A y \in 1..2 : y + x > 0
      bravo == \A y \in 1..3 : y + x > 0
      charlie == \A y \in 1..4 : y + x > 0
      delta == \A y \in 1..5 : y + x > 0
      echo == \A y \in 1..6 : y + x > 0
      foxtrot == \A y \in 1..7 : y + x > 0
      golf == \A y \in 1..8 : y + x > 0
      hotel == \A y \in 1..9 : y + x > 0
  IN  IF alpha /\ bravo /\ charlie /\ delta /\ echo /\ foxtrot /\ golf /\ hotel THEN 8 ELSE x

Of9 == x = 0 /\ x' =
  LET alpha == \A y \in 1..2 : y + x > 0
      bravo == \A y \in 1..3 : y + x > 0
      charlie == \A y \in 1..4 : y + x > 0
      delta == \A y \in 1..5 : y + x > 0
      echo == \A y \in 1..6 : y + x > 0
      foxtrot == \A y \in 1..7 : y + x > 0
      golf == \A y \in 1..8 : y + x > 0
      hotel == \A y \in 1..9 : y + x > 0
      india == \A y \in 1..10 : y + x > 0
  IN  IF alpha /\ bravo /\ charlie /\ delta /\ echo /\ foxtrot /\ golf /\ hotel /\ india THEN 9 ELSE x

Of11 == x = 0 /\ x' =
  LET alpha == \A y \in 1..2 : y + x > 0
      bravo == \A y \in 1..3 : y + x > 0
      charlie == \A y \in 1..4 : y + x > 0
      delta == \A y \in 1..5 : y + x > 0
      echo == \A y \in 1..6 : y + x > 0
      foxtrot == \A y \in 1..7 : y + x > 0
      golf == \A y \in 1..8 : y + x > 0
      hotel == \A y \in 1..9 : y + x > 0
      india == \A y \in 1..10 : y + x > 0
      juliet == \A y \in 1..11 : y + x > 0
      kilo == \A y \in 1..12 : y + x > 0
  IN  IF alpha /\ bravo /\ charlie /\ delta /\ echo /\ foxtrot /\ golf /\ hotel /\ india /\ juliet /\ kilo THEN 11 ELSE x

Of13 == x = 0 /\ x' =
  LET alpha == \A y \in 1..2 : y + x > 0
      bravo == \A y \in 1..3 : y + x > 0
      charlie == \A y \in 1..4 : y + x > 0
      delta == \A y \in 1..5 : y + x > 0
      echo == \A y \in 1..6 : y + x > 0
      foxtrot == \A y \in 1..7 : y + x > 0
      golf == \A y \in 1..8 : y + x > 0
      hotel == \A y \in 1..9 : y + x > 0
      india == \A y \in 1..10 : y + x > 0
      juliet == \A y \in 1..11 : y + x > 0
      kilo == \A y \in 1..12 : y + x > 0
      lima == \A y \in 1..13 : y + x > 0
      mike == \A y \in 1..14 : y + x > 0
  IN  IF alpha /\ bravo /\ charlie /\ delta /\ echo /\ foxtrot /\ golf /\ hotel /\ india /\ juliet /\ kilo /\ lima /\ mike THEN 13 ELSE x

Of17 == x = 0 /\ x' =
  LET alpha == \A y \in 1..2 : y + x > 0
      bravo == \A y \in 1..3 : y + x > 0
      charlie == \A y \in 1..4 : y + x > 0
      delta == \A y \in 1..5 : y + x > 0
      echo == \A y \in 1..6 : y + x > 0
      foxtrot == \A y \in 1..7 : y + x > 0
      golf == \A y \in 1..8 : y + x > 0
      hotel == \A y \in 1..9 : y + x > 0
      india == \A y \in 1..10 : y + x > 0
      juliet == \A y \in 1..11 : y + x > 0
      kilo == \A y \in 1..12 : y + x > 0
      lima == \A y \in 1..13 : y + x > 0
      mike == \A y \in 1..14 : y + x > 0
      november == \A y \in 1..15 : y + x > 0
      oscar == \A y \in 1..16 : y + x > 0
      papa == \A y \in 1..17 : y + x > 0
      quebec == \A y \in 1..18 : y + x > 0
  IN  IF alpha /\ bravo /\ charlie /\ delta /\ echo /\ foxtrot /\ golf /\ hotel /\ india /\ juliet /\ kilo /\ lima /\ mike /\ november /\ oscar /\ papa /\ quebec THEN 17 ELSE x

Of18 == x = 0 /\ x' =
  LET alpha == \A y \in 1..2 : y + x > 0
      bravo == \A y \in 1..3 : y + x > 0
      charlie == \A y \in 1..4 : y + x > 0
      delta == \A y \in 1..5 : y + x > 0
      echo == \A y \in 1..6 : y + x > 0
      foxtrot == \A y \in 1..7 : y + x > 0
      golf == \A y \in 1..8 : y + x > 0
      hotel == \A y \in 1..9 : y + x > 0
      india == \A y \in 1..10 : y + x > 0
      juliet == \A y \in 1..11 : y + x > 0
      kilo == \A y \in 1..12 : y + x > 0
      lima == \A y \in 1..13 : y + x > 0
      mike == \A y \in 1..14 : y + x > 0
      november == \A y \in 1..15 : y + x > 0
      oscar == \A y \in 1..16 : y + x > 0
      papa == \A y \in 1..17 : y + x > 0
      quebec == \A y \in 1..18 : y + x > 0
      romeo == \A y \in 1..19 : y + x > 0
  IN  IF alpha /\ bravo /\ charlie /\ delta /\ echo /\ foxtrot /\ golf /\ hotel /\ india /\ juliet /\ kilo /\ lima /\ mike /\ november /\ oscar /\ papa /\ quebec /\ romeo THEN 18 ELSE x

Of19 == x = 0 /\ x' =
  LET alpha == \A y \in 1..2 : y + x > 0
      bravo == \A y \in 1..3 : y + x > 0
      charlie == \A y \in 1..4 : y + x > 0
      delta == \A y \in 1..5 : y + x > 0
      echo == \A y \in 1..6 : y + x > 0
      foxtrot == \A y \in 1..7 : y + x > 0
      golf == \A y \in 1..8 : y + x > 0
      hotel == \A y \in 1..9 : y + x > 0
      india == \A y \in 1..10 : y + x > 0
      juliet == \A y \in 1..11 : y + x > 0
      kilo == \A y \in 1..12 : y + x > 0
      lima == \A y \in 1..13 : y + x > 0
      mike == \A y \in 1..14 : y + x > 0
      november == \A y \in 1..15 : y + x > 0
      oscar == \A y \in 1..16 : y + x > 0
      papa == \A y \in 1..17 : y + x > 0
      quebec == \A y \in 1..18 : y + x > 0
      romeo == \A y \in 1..19 : y + x > 0
      sierra == \A y \in 1..20 : y + x > 0
  IN  IF alpha /\ bravo /\ charlie /\ delta /\ echo /\ foxtrot /\ golf /\ hotel /\ india /\ juliet /\ kilo /\ lima /\ mike /\ november /\ oscar /\ papa /\ quebec /\ romeo /\ sierra THEN 19 ELSE x

Next == Of8 \/ Of9 \/ Of11 \/ Of13 \/ Of17 \/ Of18 \/ Of19

====
