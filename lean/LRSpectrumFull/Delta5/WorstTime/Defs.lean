module

public import LRSpectrumFull.Delta5.TheoremT

/-
  WorstTime/Defs: the worst first lonely time `T_d(δ)`.

  Normalisation (WOW_3): base speed 1 (the base runner has `Good δ t`), `d` further speeds
  `z ∈ [1,∞)^d`, level `δ`.  A lonely time of `z` is `t` with `Good δ t` and `Good δ (t * z i)`
  for all `i` (the same predicate as `LonelyTime.theorem_T`).  `firstLonely δ z` is the
  infimum of lonely times `t ≥ 0`; `worstTime d δ = T_d(δ)` is the supremum over `z ∈ [1,∞)^d`.
-/

@[expose] public section

open LonelyTime

namespace Delta5.WorstTime

/-- `t` is a lonely time for the speeds `z` (base runner of speed 1 included) at level `δ`. -/
def LonelyAt (δ : ℝ) {d : ℕ} (z : Fin d → ℝ) (t : ℝ) : Prop :=
  Good δ t ∧ ∀ i, Good δ (t * z i)

/-- The first lonely time of `z` at level `δ`: the infimum of the lonely times `t ≥ 0`. -/
noncomputable def firstLonely (δ : ℝ) {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ LonelyAt δ z t}

/-- Speed vectors in `[1,∞)^d`. -/
def Speeds (d : ℕ) : Type := {z : Fin d → ℝ // ∀ i, 1 ≤ z i}

instance (d : ℕ) : Nonempty (Speeds d) := ⟨⟨fun _ => 1, fun _ => le_refl _⟩⟩

/-- `T_d(δ) = sup_{z ∈ [1,∞)^d} (first lonely time of z)`. -/
noncomputable def worstTime (d : ℕ) (δ : ℝ) : ℝ :=
  sSup (Set.range fun z : Speeds d => firstLonely δ z.1)

/-- Upper bound statement: every `z ∈ [1,∞)^d` has a lonely time in `[0,c]`. -/
def UpperBound (d : ℕ) (δ c : ℝ) : Prop :=
  ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) → ∃ t, 0 ≤ t ∧ t ≤ c ∧ LonelyAt δ z t

/-- Lower bound statement: for every `T < c` some `z ∈ [1,∞)^d` has no lonely time in `[0,T]`. -/
def LowerBound (d : ℕ) (δ c : ℝ) : Prop :=
  ∀ T, T < c → ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ ∀ t, 0 ≤ t → t ≤ T → ¬ LonelyAt δ z t

theorem firstLonely_le {δ : ℝ} {d : ℕ} {z : Fin d → ℝ} {t : ℝ} (h0 : 0 ≤ t) (h : LonelyAt δ z t) :
    firstLonely δ z ≤ t :=
  csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨h0, h⟩

/-- `T_d(δ) = c` from the two halves. -/
theorem worstTime_eq {d : ℕ} {δ c : ℝ} (hup : UpperBound d δ c) (hlow : LowerBound d δ c) :
    worstTime d δ = c := by
  have hbdd : BddAbove (Set.range fun z : Speeds d => firstLonely δ z.1) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, h0, htc, h⟩ := hup z.1 z.2
    exact (firstLonely_le h0 h).trans htc
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, h0, htc, h⟩ := hup z.1 z.2
    exact (firstLonely_le h0 h).trans htc
  · by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hno⟩ := hlow ((worstTime d δ + c) / 2) (by linarith)
    have hne : ({t : ℝ | 0 ≤ t ∧ LonelyAt δ z t}).Nonempty := by
      obtain ⟨t, h0, _, h⟩ := hup z hz
      exact ⟨t, h0, h⟩
    have h1 : (worstTime d δ + c) / 2 ≤ firstLonely δ z := by
      apply le_csInf hne
      rintro t ⟨h0, h⟩
      by_contra hlt
      push Not at hlt
      exact hno t h0 hlt.le h
    have h2 : firstLonely δ z ≤ worstTime d δ :=
      le_csSup hbdd ⟨⟨z, hz⟩, rfl⟩
    linarith

end Delta5.WorstTime
