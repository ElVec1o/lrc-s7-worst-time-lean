module

public import LRSpectrumFull.Delta5.WorstTime.S7.Final
public import LRSpectrumFull.Delta5.WorstTime.S7R.Glue

/-!
# S7R final: `S_7 = 26433/17672` from the kernel-checked machine statements

`Glue.hunit`, `Glue.hslab` (replay of the 49 certificate statements, under `hT0`) have exactly the bodies of
`S7.HUnit`, `S7.HSlab`; `S7.dubatsS_seven_eq_X` therefore applies.  Remaining hypotheses: the two released
search statements `hL : St 4 L23`, `hP1 : P1_stmt` (tiles Lemma U and `W_3`) and `hT0` (the 50 certified list statements).
-/

@[expose] public section

namespace Delta5.WorstTime.S7R

open RiffordN6 (St L23 P1_stmt)

/-- **Dubats' `S_7 = 26433/17672`**, modulo `hL`, `hP1`, `hT0` (all three are statements proved by the finished `N_6 = 2` replay). -/
theorem dubatsS_seven_eq_X_of_lists (hL : St 4 L23) (hP1 : P1_stmt)
    (hT0 : ∀ L ∈ Ck.table, St (L.1 - 1) L.2) : Bridge.dubatsS 7 = 26433 / 17672 :=
  Delta5.WorstTime.S7.dubatsS_seven_eq_X hL hP1 (Ck.hunit hT0) (Ck.hslab hT0)

end Delta5.WorstTime.S7R
