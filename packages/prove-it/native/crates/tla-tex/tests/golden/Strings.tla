---- MODULE Strings ----
Greeting == "hello world"
Escaped == "a \"quoted\" - word"
Pair == <<"x", 1>>
Rec == [a |-> 1, b_c |-> "two", _d |-> 3]
F[i \in 1..3] == i * 2
Seq2 == F[2]^2
====
