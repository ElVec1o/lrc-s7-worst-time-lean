module

public import LRSpectrumFull.Delta5.WorstTime.S7.Compose
public import LRSpectrumFull.Delta5.New.TLB.D6

/-!
# S7/Final: `S_7 = 26433/17672` (upper bound from `Compose`, lower bound from TLB D6)

STATUS: written 2026-12-27 by seat LEAN_S7A (Sonnet 5.5). WRITTEN, NOT COMPILED.
Intended destination: `programme/lean-mathlib/LRSpectrumFull/Delta5/WorstTime/S7/Final.lean`.

Link to the lower bound.  `Delta5.WorstTime.TLB.D6.lower : LowerBound 6 (1/8) (26433/17672)` is
literally the `hlow` argument of `Delta5.WorstTime.worstTime_eq` at `d = 6`, `δ = 1/8`,
`c = 26433/17672`; no translation is needed.  What is NOT in Lean: the identification of
`worstTime 6 (1/8)` with Dubats' `S_7` beyond the dictionary `dubatsS k := worstTime (k-1) (1/(k+1))`
of `Bridge.lean` (a definition-level dictionary, reading of OPUS_T6 section 1, not a theorem).
-/

@[expose] public section

namespace Delta5.WorstTime.S7

open RiffordN6 (St L23 P1_stmt)

/-- **`T_6(1/8) = 26433/17672`**, conditional on the released search statements and the 49 machine
statements `HUnit`, `HSlab` (replay obligations). -/
theorem worstTime_six_eq_X (hL : St 4 L23) (hP1 : P1_stmt) (HU : HUnit) (HS : HSlab) :
    worstTime 6 (1/8) = 26433/17672 :=
  worstTime_eq (upperBound_six_X hL hP1 HU HS) Delta5.WorstTime.TLB.D6.lower

/-- Dubats' `S_7`, in the dictionary of `Bridge.lean`: `S_7 = 26433/17672` (same hypotheses). -/
theorem dubatsS_seven_eq_X (hL : St 4 L23) (hP1 : P1_stmt) (HU : HUnit) (HS : HSlab) :
    Bridge.dubatsS 7 = 26433/17672 := by
  have h := worstTime_six_eq_X hL hP1 HU HS
  have e1 : (7 : ℕ) - 1 = 6 := rfl
  have e2 : (1 : ℝ) / (((7 : ℕ) : ℝ) + 1) = 1 / 8 := by norm_num
  unfold Bridge.dubatsS
  rw [e1, e2]
  exact h

end Delta5.WorstTime.S7

#print axioms Delta5.WorstTime.S7.worstTime_six_eq_X
#print axioms Delta5.WorstTime.S7.dubatsS_seven_eq_X
