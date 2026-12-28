module

public import LRSpectrumFull.RiffordN6C.E.Final6
public import LRSpectrumFull.Delta5.WorstTime.S7R.RFinal

/-!
# S7R final 2: the three remaining hypotheses from the finished `N_6 = 2` kernel replay

`RiffordN6.Ck.lists_ok` (the 50 certified list statements) and `RiffordN6.Ck.P1_ok` are theorems of the `N_6` replay
(module `RiffordN6C.E.Final6`, compiled public oleans of the bridge CI run, release `n6closure-v1`).
Together with `RFinal.dubatsS_seven_eq_X_of_lists` this gives `Bridge.dubatsS 7 = 26433/17672` with no hypothesis.
-/

@[expose] public section

namespace Delta5.WorstTime.S7R

open RiffordN6 (St L23 P1_stmt)

theorem lists_St (L : Nat × List (Nat × Int)) (hL : L ∈ Ck.table) : St (L.1 - 1) L.2 :=
  RiffordN6.st_of_search (RiffordN6.Ck.lists_ok L hL)

theorem hL_of : St 4 L23 :=
  RiffordN6.st_of_search (RiffordN6.Ck.lists_of RiffordN6.Ck.lists_ok _ RiffordN6.L23_mem)

theorem hP1_of : P1_stmt := RiffordN6.Ck.P1_ok

/-- **Dubats' `S_7 = 26433/17672`** (`Bridge.dubatsS 7 = worstTime 6 (1/8)`), from the kernel-checked machine statements
and the `N_6` search statements. -/
theorem dubatsS_seven_eq_X : Bridge.dubatsS 7 = 26433 / 17672 :=
  dubatsS_seven_eq_X_of_lists hL_of hP1_of lists_St

end Delta5.WorstTime.S7R
