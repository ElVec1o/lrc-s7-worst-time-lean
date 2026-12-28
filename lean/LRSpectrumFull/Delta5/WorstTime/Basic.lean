module

public import LRSpectrumFull.Delta5.WorstTime.Defs
public import Mathlib.Tactic
public import Mathlib.Data.Fin.Tuple.Sort

/-
  WorstTime/Basic: elementary facts on `Good δ`: interval form, windows, margins, L1.
-/

@[expose] public section

open LonelyTime

namespace Delta5.WorstTime

theorem good_of_icc {δ u : ℝ} (n : ℤ) (h1 : (n : ℝ) + δ ≤ u) (h2 : u ≤ n + 1 - δ) : Good δ u := by
  unfold Good
  set k := round u with hk
  rcases le_or_gt k n with hkn | hkn
  · have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have := le_abs_self (u - k)
    linarith
  · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hkn
    have := neg_le_abs (u - k)
    linarith

theorem icc_of_good {δ u : ℝ} (h : Good δ u) : ∃ n : ℤ, (n : ℝ) + δ ≤ u ∧ u ≤ n + 1 - δ := by
  have hf := Int.floor_le u
  have hf1 := Int.lt_floor_add_one u
  by_cases h1 : u - ⌊u⌋ < δ
  · exact absurd h (not_good_of_abs ⌊u⌋ (by rw [abs_of_nonneg (by linarith)]; exact h1))
  · by_cases h2 : 1 - δ < u - ⌊u⌋
    · exact absurd h (not_good_of_abs (⌊u⌋ + 1) (by
        push_cast
        rw [abs_of_nonpos (by linarith)]; linarith))
    · exact ⟨⌊u⌋, by linarith, by linarith⟩

theorem good_in_window {δ : ℝ} (h0 : 0 < δ) (h2 : 2 * δ ≤ 1) (A : ℝ) :
    ∃ u, A ≤ u ∧ u ≤ A + 2 * δ ∧ Good δ u := by
  have hf := Int.floor_le A
  have hf1 := Int.lt_floor_add_one A
  by_cases h1 : A < ⌊A⌋ + δ
  · exact ⟨⌊A⌋ + δ, by linarith, by linarith, good_of_icc ⌊A⌋ (by linarith) (by linarith)⟩
  · by_cases h3 : (⌊A⌋ : ℝ) + 1 - δ < A
    · refine ⟨⌊A⌋ + 1 + δ, by linarith, by linarith, good_of_icc (⌊A⌋ + 1) ?_ ?_⟩ <;>
        push_cast <;> linarith
    · exact ⟨A, le_refl _, by linarith, good_of_icc ⌊A⌋ (by linarith) (by linarith)⟩

/-- A closed interval of length `≥ 2δ/w` contains a good point of a runner of speed `w`. -/
theorem exists_good_mul {δ : ℝ} (h0 : 0 < δ) (h2 : 2 * δ ≤ 1) {w : ℝ} (hw : 0 < w) (α ℓ : ℝ)
    (hℓ : 2 * δ / w ≤ ℓ) : ∃ t, α ≤ t ∧ t ≤ α + ℓ ∧ Good δ (t * w) := by
  obtain ⟨u, hu1, hu2, hg⟩ := good_in_window h0 h2 (α * w)
  refine ⟨u / w, ?_, ?_, by rwa [div_mul_cancel₀ _ hw.ne']⟩
  · rw [le_div_iff₀ hw]; exact hu1
  · rw [div_le_iff₀ hw]
    have : 2 * δ ≤ ℓ * w := by rwa [div_le_iff₀ hw] at hℓ
    nlinarith

theorem good_margin {δ δ' u0 u : ℝ} (hg : Good δ' u0) (hu : |u - u0| ≤ δ' - δ) : Good δ u := by
  obtain ⟨n, h1, h2⟩ := icc_of_good hg
  rw [abs_le] at hu
  exact good_of_icc n (by linarith) (by linarith)

/-- L1: for every `z ≥ 1` there is `t ∈ [1/3, 2/3]` with `Good (1/3) (t z)`. -/
theorem L1 {z : ℝ} (hz : 1 ≤ z) : ∃ t, 1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧ Good (1 / 3) (t * z) := by
  have hz0 : 0 < z := by linarith
  rcases le_or_gt z 2 with h | h
  · refine ⟨2 / (3 * z), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
    · have : 2 / (3 * z) * z = 2 / 3 := by field_simp
      rw [this]
      exact good_of_icc 0 (by norm_num) (by norm_num)
  · obtain ⟨u, hu1, hu2, hg⟩ := good_in_window (δ := 1 / 3) (by norm_num) (by norm_num) (z / 3)
    refine ⟨u / z, ?_, ?_, by rwa [div_mul_cancel₀ _ hz0.ne']⟩
    · rw [le_div_iff₀ hz0]; linarith
    · rw [div_le_iff₀ hz0]; linarith

/-- It suffices to treat sorted speeds. -/
theorem upper_of_sorted {d : ℕ} {δ c : ℝ}
    (h : ∀ z : Fin d → ℝ, Monotone z → (∀ i, 1 ≤ z i) → ∃ t, 0 ≤ t ∧ t ≤ c ∧ LonelyAt δ z t) :
    UpperBound d δ c := by
  intro z hz
  set σ := Tuple.sort z with hσ
  have hmono : Monotone (z ∘ σ) := Tuple.monotone_sort z
  obtain ⟨t, h0, h1, hb, hall⟩ := h (z ∘ σ) hmono (fun i => hz _)
  refine ⟨t, h0, h1, hb, fun j => ?_⟩
  have := hall (σ.symm j)
  simpa using this

end Delta5.WorstTime
