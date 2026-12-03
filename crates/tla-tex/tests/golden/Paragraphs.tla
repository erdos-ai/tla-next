---- MODULE Paragraphs ----
CONSTANTS key, NextState
\***********************
\*   name:   The initial key.
\*   value:  The next state.
\*
\*    1. Read the key.
\*       Use NextState if necessary.
\*    2. Follow the pointer.
\*
\*    `^ \begin{describe}{gnat:}
\*        \item[gnat:] A tiny insect.
\*       \end{describe} ^'
\* `~ gnat: A tiny insect. ~'
\***********************
(* One line (with punctuation): NextState' = key.
   Another line with a proof step <1>2 and a hyphenated word. *)
====
