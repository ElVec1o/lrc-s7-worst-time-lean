module

public import LRSpectrumFull.Delta5.WorstTime.S7.Core

/-!
# S7/Slab: the slab lemma (round-0 reduction slab -> original frame)

STATUS: written 2026-12-27 by seat LEAN_S7A (Sonnet 5.5). WRITTEN, NOT COMPILED.
Intended destination: `programme/lean-mathlib/LRSpectrumFull/Delta5/WorstTime/S7/Slab.lean`.

Frame.  Original frame: sorted `z : Fin 6 → ℝ`, `z 0 = z₁ ∈ [A, B]` (`A > 0`), `w_i = z_{i+1}/z₁`
(`i : Fin 5`, ratios to the runner of speed `z₁`; `w 0 = r_3`).  The slab statement lives in the frame
whose base runner is the runner of speed `z₁`, with time `s = t z₁`:
a time `s ∈ [B/8, 7A/8]` inside one lap piece `[r + 1/8, r + 7/8]` (this is the base-`z₁` runner being
`1/8`-good at `s`) with `1/8 ≤ nd (s w_i)` for the five ratios.
Hand proof of the lemma (3 lines): `t = s/z₁ ∈ [B/(8 z₁), 7A/(8 z₁)] ⊆ [1/8, 7/8]` because
`A ≤ z₁ ≤ B`; runner 1 (speed 1) is good since `t ∈ [1/8, 7/8]`; runner 2 (speed `z₁`) is good at
`t z₁ = s` by the lap piece; runner `i+3` (speed `z_{i+1}`) is good at `t z_{i+1} = s w_i`.
-/

@[expose] public section

open CoveringAtInfinity Set

namespace Delta5.WorstTime.S7

open RiffordN5 (le_nd_of_Icc)

/-- The slab statement for `z₁ ∈ [A, B]` and `r_3 = w 0` in the set `R`
(a replay obligation of the machine certificates `T7S_*`, `T7Z_*`): five sorted ratios `w_i ≥ 1`,
a time `s ∈ [B/8, 7A/8]` in a lap piece `[r + 1/8, r + 7/8]` with all five ratios good at `s`. -/
def SlabStmt (A B : ℝ) (R : ℝ → Prop) : Prop :=
  ∀ w : Fin 5 → ℝ, Monotone w → 1 ≤ w 0 → R (w 0) →
    ∃ (s : ℝ) (r : ℤ), B/8 ≤ s ∧ s ≤ 7 * A / 8 ∧ (r:ℝ) + 1/8 ≤ s ∧ s ≤ (r:ℝ) + 7/8 ∧
      ∀ i, 1/8 ≤ nd (s * w i)

/-- **Slab lemma.**  If the slab statement holds on `[A, B]` (with `0 < A`) and `r_3 = z₂/z₁ ∈ R`,
then `Round0 z` (a time in `[1/8, 7/8]` at which all six runners `z_i` are `1/8`-good). -/
theorem slab_round0 {A B : ℝ} {R : ℝ → Prop} (hS : SlabStmt A B R) (z : Fin 6 → ℝ)
    (hz : Monotone z) (hA : 0 < A) (h1 : A ≤ z 0) (h2 : z 0 ≤ B) (hr : R (z 1 / z 0)) :
    Round0 z := by
  have h0 : 0 < z 0 := lt_of_lt_of_le hA h1
  have hwm : Monotone (fun i : Fin 5 => z i.succ / z 0) := fun i j hij =>
    div_le_div_of_nonneg_right (hz (Fin.succ_le_succ_iff.2 hij)) h0.le
  have hw1 : 1 ≤ (fun i : Fin 5 => z i.succ / z 0) 0 :=
    (one_le_div h0).2 (hz (Fin.zero_le _))
  have hR : R ((fun i : Fin 5 => z i.succ / z 0) 0) := by
    show R (z 1 / z 0)
    exact hr
  obtain ⟨s, r, hs1, hs2, hr1, hr2, hg⟩ := hS (fun i : Fin 5 => z i.succ / z 0) hwm hw1 hR
  refine ⟨s / z 0, ?_, ?_, fun i => ?_⟩
  · rw [le_div_iff₀ h0]; linarith
  · rw [div_le_iff₀ h0]; linarith
  · refine Fin.cases ?_ (fun i => ?_) i
    · have e : s / z 0 * z 0 = s := div_mul_cancel₀ s h0.ne'
      rw [e]
      exact le_nd_of_Icc r hr1 (by linarith) (by norm_num)
    · have e : s / z 0 * z i.succ = s * (z i.succ / z 0) := by ring
      rw [e]
      exact hg i

end Delta5.WorstTime.S7
