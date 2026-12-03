theory ExportInduct imports Constant Zenon begin

ML \<open>
local
  fun nat n =
    if n < 128 then String.str (Char.chr n)
    else String.str (Char.chr (128 + n mod 128)) ^ nat (n div 128)
  fun int n = nat (if n < 0 then ~2 * n - 1 else 2 * n)
  fun array xs = nat (length xs) ^ String.concat xs
  fun intern table value =
    (case find_index (fn x => x = value) (! table) of
      ~1 => let val id = length (! table) in table := ! table @ [value]; nat id end
    | id => nat id)

  val names = Unsynchronized.ref ([] : string list)
  val types = Unsynchronized.ref ([] : string list)
  val terms = Unsynchronized.ref ([] : string list)
  val name = intern names

  fun typ (Type (s, Ts)) = intern types (nat 0 ^ name s ^ array (map typ Ts))
    | typ (TFree (s, [])) = intern types (nat 1 ^ name s)
    | typ (TVar ((s, i), [])) = intern types (nat 2 ^ name s ^ int i)
    | typ _ = error "Sorted type in TLA+ induction rule"

  fun term (Const (s, T)) = intern terms (nat 0 ^ name s ^ typ T)
    | term (Free (s, T)) = intern terms (nat 1 ^ name s ^ typ T)
    | term (Var ((s, i), T)) = intern terms (nat 2 ^ name s ^ int i ^ typ T)
    | term (Bound i) = intern terms (nat 3 ^ int i)
    | term (Abs (s, T, t)) = intern terms (nat 4 ^ name s ^ typ T ^ term t)
    | term (f $ x) = intern terms (nat 5 ^ term f ^ term x)

  fun export ctxt =
    let
      val rules = map #2 (Raw_Simplifier.dest_simps (simpset_of ctxt))
      fun proposition th =
        if null (Thm.hyps_of th) andalso null (Thm.tpairs_of th) then term (Thm.prop_of th)
        else error "Induction rule with hypotheses or constraints"
      val ids = map proposition rules
      val header = array (map (fn s => nat (size s) ^ s) (! names)) ^ nat (length (! names))
      (* The remaining logic.bin fields are the object logic, claset, and context rule tables. *)
      val empty_tables = String.concat (replicate (11 + 16 + 4) (array []))
      val bytes = header ^ array (! types) ^ array (! terms) ^ array ids ^ empty_tables
    in
      File.write (Resources.master_directory (Proof_Context.theory_of ctxt) + Path.basic "induct.bin") bytes;
      ctxt
    end
in
  val _ = Induct.map_simpset export (Context.Proof @{context})
end
\<close>

end
