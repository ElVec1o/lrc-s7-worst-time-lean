module

public import LRSpectrumFull.Delta5.WorstTime.Defs
public import LRSpectrumFull.RiffordN6.Main
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# S7/Core: round-0 predicates and the bridge to `LonelyAt` (level `1/8`, six further speeds)

STATUS: written 2026-12-27 by seat LEAN_S7A (Sonnet 5.5). WRITTEN, NOT COMPILED.
Intended destination: `programme/lean-mathlib/LRSpectrumFull/Delta5/WorstTime/S7/Core.lean`.

Dictionary.  `z : Fin 6 → ℝ` is the sorted vector `(v_2, ..., v_7)/v_1` of the seven speeds with
base `v_1 = 1`; `z 0 = z_1 = v_2/v_1`, `z 1/z 0 = r_3 = v_3/v_2`.  `nd x = |x - round x|`
(`CoveringAtInfinity.nd`), and `LonelyTime.Good δ x` is by definition `δ ≤ |x - round x|`, so
`Good (1/8) x` and `1/8 ≤ nd x` are the same proposition up to unfolding.

* `Round0 z`  : a time `s ∈ [1/8, 7/8]` with `1/8 ≤ nd (s z_i)` for all six `i` (round 0: `tau ≤ 7/8`;
  the base runner is then automatically good).
* `UnitWin z` : a time in `[1/8, 7/8] ∪ [9/8, X]`, `X = 26433/17672`, good for all six `z_i`
  (the unit-frame statements of S7_FINAL: conclusion `tau ≤ X`).
* `TimeBound z` : `0 ≤ s ≤ X` with the base runner and all six `z_i` good.
-/

@[expose] public section

open CoveringAtInfinity Set

namespace Delta5.WorstTime.S7

open RiffordN5 (le_nd_of_Icc)

/-- Round-0 conclusion: a time in `[1/8, 7/8]` at which all six runners `z_i` are `1/8`-good
(the base runner is good because the time lies in the first lap window). -/
def Round0 (z : Fin 6 → ℝ) : Prop :=
  ∃ s : ℝ, 1/8 ≤ s ∧ s ≤ 7/8 ∧ ∀ i, 1/8 ≤ nd (s * z i)

/-- Unit-frame conclusion (windows `[1/8,7/8]` and `[9/8, X]`, `X = 26433/17672`). -/
def UnitWin (z : Fin 6 → ℝ) : Prop :=
  ∃ s : ℝ, ((1/8 ≤ s ∧ s ≤ 7/8) ∨ (9/8 ≤ s ∧ s ≤ 26433/17672)) ∧ ∀ i, 1/8 ≤ nd (s * z i)

/-- A time `s ∈ [0, X]` good for the base runner and for all six `z_i`. -/
def TimeBound (z : Fin 6 → ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 26433/17672 ∧ 1/8 ≤ nd s ∧ ∀ i, 1/8 ≤ nd (s * z i)

/-- Round 0 implies `tau ≤ 7/8 ≤ X`. -/
theorem round0_timeBound {z : Fin 6 → ℝ} (h : Round0 z) : TimeBound z := by
  obtain ⟨s, h1, h2, hg⟩ := h
  refine ⟨s, by linarith, by linarith, ?_, hg⟩
  exact le_nd_of_Icc 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)

/-- A unit-frame window time gives `tau ≤ X` (the window `[9/8, X]` lies in the lap `[1+1/8, 2-1/8]`). -/
theorem unitWin_timeBound {z : Fin 6 → ℝ} (h : UnitWin z) : TimeBound z := by
  obtain ⟨s, hw, hg⟩ := h
  rcases hw with ⟨a, b⟩ | ⟨a, b⟩
  · refine ⟨s, by linarith, by linarith, ?_, hg⟩
    exact le_nd_of_Icc 0 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  · refine ⟨s, by linarith, b, ?_, hg⟩
    exact le_nd_of_Icc 1 (by push_cast; linarith) (by push_cast; linarith) (by norm_num)

/-- `TimeBound` is exactly the statement that the first lonely time of `z` is `≤ X`, as `LonelyAt`. -/
theorem lonelyAt_of_timeBound {z : Fin 6 → ℝ} (h : TimeBound z) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 26433/17672 ∧ LonelyAt (1/8) z t := by
  obtain ⟨s, h0, hs, hb, hg⟩ := h
  refine ⟨s, h0, hs, ?_⟩
  exact ⟨hb, fun i => hg i⟩

/-- `LonelyAt` is invariant under permuting the speeds. -/
theorem lonelyAt_perm {δ : ℝ} {d : ℕ} {z : Fin d → ℝ} {t : ℝ} (σ : Equiv.Perm (Fin d))
    (h : LonelyAt δ (z ∘ σ) t) : LonelyAt δ z t := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun i => ?_⟩
  have := h2 (σ.symm i)
  simpa using this

end Delta5.WorstTime.S7
