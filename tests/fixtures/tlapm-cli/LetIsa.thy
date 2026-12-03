(* automatically generated -- do not edit manually *)
theory LetIsa imports Constant Zenon begin
ML_command \<open> writeln ("*** TLAPS PARSED\n"); \<close>
consts
  "isReal" :: c
  "isa_slas_a" :: "[c,c] => c"
  "isa_bksl_diva" :: "[c,c] => c"
  "isa_perc_a" :: "[c,c] => c"
  "isa_peri_peri_a" :: "[c,c] => c"
  "isInfinity" :: c
  "isa_lbrk_rbrk_a" :: "[c] => c"
  "isa_less_more_a" :: "[c] => c"

lemma ob'1:
(* usable definition CONSTANT_EnabledWrapper_ suppressed *)
(* usable definition CONSTANT_CdotWrapper_ suppressed *)
fixes a_CONSTANTunde_Punde_a
fixes a_CONSTANTunde_Qunde_a
assumes v'6: "(((a_CONSTANTunde_Punde_a) \<and> (a_CONSTANTunde_Qunde_a)))"
shows "(((a_CONSTANTunde_Qunde_a) \<and> (a_CONSTANTunde_Punde_a)))"(is "PROP ?ob'1")
proof -
ML_command \<open> writeln "*** TLAPS ENTER 1"; \<close>
show "PROP ?ob'1"
using assms by auto
ML_command \<open> writeln "*** TLAPS EXIT 1"; \<close> qed
end
