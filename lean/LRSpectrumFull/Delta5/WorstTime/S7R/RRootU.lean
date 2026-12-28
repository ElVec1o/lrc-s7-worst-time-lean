module

public import LRSpectrumFull.Delta5.WorstTime.S7.Cover
public import LRSpectrumFull.Delta5.WorstTime.S7R.RSoundF
public import LRSpectrumFull.Delta5.WorstTime.S7R.RAsmDefs

/-!
# S7R root bridge, unit statements

A covered root cell of the unit statement `unitS` (scale `H = 17672`, windows `[1/8, 7/8]` and
`[9/8, X]`, `X = 26433/17672`), whose rows are base rows or the extra rows of the id parameters,
gives `UnitBox c b` (the body of `Compose.UnitStmtBox`) for the band `b` of the column `c`.
-/

@[expose] public section

open CoveringAtInfinity Set

namespace Delta5.WorstTime.S7R.Ck

open Delta5.WorstTime.S7 (Col Band Kind ZIn RIn UnitWin)

lemma rowSat_of_list (L : Nat) (l : List Int) (x : Nat → ℝ)
    (h : 0 ≤ ∑ t ∈ Finset.range L, ((l.getD t 0 : ℤ) : ℝ) * x t) : RowSat L x (packRow l) := by
  intro hc
  have E := (rep_packFrom l 0).cf_eq hc
  unfold ev
  rw [show packRow l = packFrom l 0 from rfl, E]
  simpa using h

/-- The unit statement of all 16 unit bands. -/
def unitS : Stmt := mkSt true 7 2209 [(0, 2209, 15463), (0, 19881, 26433)]

def row7 (a0 a1 a2 : Int) : List Int := [a0, a1, a2, 0, 0, 0, 0]

lemma rowSat7 (x : Nat → ℝ) (a0 a1 a2 : Int) (h : 0 ≤ (a0 : ℝ) * x 0 + a1 * x 1 + a2 * x 2) :
    RowSat 7 x (packRow (row7 a0 a1 a2)) := by
  apply rowSat_of_list
  simpa [row7, Finset.sum_range_succ] using h

/-- Scale of the unit statement. -/
def QU : Int := 17672

/-- Extra rows of the unit ids: `H` (`z₁ ≤ he/hf`), `L` (`z₁ ≥ lc/ld`, omitted for `1`), cap `C` (`r₃ ≤ a/b`), low `O` (`r₃ ≥ a/b`). -/
def unitEx (lc ld he hf : Nat) (cap low : Option (Nat × Nat)) : List (List Int) :=
  [row7 (-((hf : Int) * QU)) ((he : Int) * QU) 0] ++
  (if lc = 1 ∧ ld = 1 then [] else [row7 ((ld : Int) * QU) (-((lc : Int) * QU)) 0]) ++
  (match cap with | none => [] | some (a, b) => [row7 0 (-((b : Int) * QU)) ((a : Int) * QU)]) ++
  (match low with | none => [] | some (a, b) => [row7 0 ((b : Int) * QU) (-((a : Int) * QU))])

/-- Hypotheses on the configuration that make the extra rows hold. -/
def UnitHyp (lc ld he hf : Nat) (cap low : Option (Nat × Nat)) (z : Fin 6 → ℝ) : Prop :=
  (hf : ℝ) * z 0 ≤ he ∧ (lc : ℝ) ≤ ld * z 0 ∧
  (∀ p, cap = some p → (p.2 : ℝ) * z 1 ≤ p.1 * z 0) ∧ (∀ p, low = some p → (p.1 : ℝ) * z 0 ≤ p.2 * z 1)

lemma pt_unit_vals (w : Fin 6 → ℝ) : pt unitS w 0 = 1 ∧ pt unitS w 1 = 1 / w 0 ∧ pt unitS w 2 = 1 / w 1 := by
  refine ⟨by simp [pt], ?_, ?_⟩
  · have := pt_rho (S := unitS) (w := w) (by decide) ⟨0, by decide⟩
    simpa [rho] using this
  · have := pt_rho (S := unitS) (w := w) (by decide) ⟨1, by decide⟩
    simpa [rho] using this

lemma unitEx_sat {lc ld he hf : Nat} {cap low : Option (Nat × Nat)} {z : Fin 6 → ℝ}
    (h1 : ∀ i, 1 ≤ z i) (hy : UnitHyp lc ld he hf cap low z) :
    ∀ r ∈ unitEx lc ld he hf cap low, RowSat unitS.L (pt unitS z) (packRow r) := by
  obtain ⟨vals0, vals1, vals2⟩ := pt_unit_vals z
  have z0 : 0 < z 0 := lt_of_lt_of_le one_pos (h1 0)
  have z1 : 0 < z 1 := lt_of_lt_of_le one_pos (h1 1)
  have hQ : ((QU : ℤ) : ℝ) = 17672 := by norm_num [QU]
  intro r hr
  have hL : unitS.L = 7 := by decide
  rw [hL]
  simp only [unitEx, List.mem_append, List.mem_singleton, List.mem_ite_nil_left] at hr
  rcases hr with ((rfl | ⟨_, rfl⟩) | hc) | hl
  · apply rowSat7; rw [vals0, vals1]; push_cast; rw [hQ]
    have a : (hf : ℝ) ≤ he * (1 / z 0) := by
      rw [← div_eq_mul_one_div, le_div_iff₀ z0]; linarith [hy.1]
    nlinarith [a]
  · apply rowSat7; rw [vals0, vals1]; push_cast; rw [hQ]
    have a : (lc : ℝ) * (1 / z 0) ≤ ld := by
      rw [← div_eq_mul_one_div, div_le_iff₀ z0]; linarith [hy.2.1]
    nlinarith [a]
  · cases hcap : cap with
    | none => rw [hcap] at hc; simp at hc
    | some p =>
      rw [hcap] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      have hp := hy.2.2.1 p hcap
      apply rowSat7; rw [vals0, vals2, vals1]; push_cast; rw [hQ]
      have a : (p.2 : ℝ) * (1 / z 0) ≤ p.1 * (1 / z 1) := by
        rw [← div_eq_mul_one_div, ← div_eq_mul_one_div, div_le_div_iff₀ z0 z1]; linarith [hp]
      nlinarith [a]
  · cases hlow : low with
    | none => rw [hlow] at hl; simp at hl
    | some p =>
      rw [hlow] at hl
      simp only [List.mem_singleton] at hl
      subst hl
      have hp := hy.2.2.2 p hlow
      apply rowSat7; rw [vals0, vals2, vals1]; push_cast; rw [hQ]
      have a : (p.1 : ℝ) * (1 / z 1) ≤ p.2 * (1 / z 0) := by
        rw [← div_eq_mul_one_div, ← div_eq_mul_one_div, div_le_div_iff₀ z1 z0]; linarith [hp]
      nlinarith [a]


/-- The body of `Compose.UnitStmtBox`. -/
def UnitBox (c : Col) (b : Band) : Prop :=
  ∀ z : Fin 6 → ℝ, Monotone z → ZIn c (z 0) → RIn b (z 1 / z 0) → UnitWin z

/-- Numeric side conditions linking the id parameters to the column and the band (decided). -/
def unitNumB (c : Col) (b : Band) (lc ld he hf : Nat) (cap low : Option (Nat × Nat)) : Bool :=
  decide (28 ≤ c.zlo) && decide (lc * 28 ≤ c.zlo * ld) &&
  (match c.zhi with | some h => decide (hf * h ≤ he * 28) | none => false) &&
  (match cap with
    | none => true
    | some p => match b.rhi with | some k => decide (k * p.2 ≤ p.1 * 9) | none => false) &&
  (match low with | none => true | some p => decide (p.1 * 9 ≤ b.rlo * p.2))

theorem unit_of_cov (c : Col) (b : Band) (lc ld he hf : Nat) (cap low : Option (Nat × Nat))
    (hnum : unitNumB c b lc ld he hf cap low = true) (G0 : List (List Int))
    (hG0 : ∀ r ∈ G0, r ∈ baseRows unitS ++ unitEx lc ld he hf cap low) (hcov : Cov unitS G0) :
    UnitBox c b := by
  intro z hz hZ hR
  unfold unitNumB at hnum
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnum
  obtain ⟨⟨⟨⟨h28, hlc⟩, hhi⟩, hcap⟩, hlow⟩ := hnum
  obtain ⟨hz1, hz2⟩ := hZ
  have hlo' : (1 : ℝ) ≤ z 0 := by
    have : (28 : ℝ) ≤ c.zlo := by exact_mod_cast h28
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 28)] at hz1
    linarith
  have z0 : 0 < z 0 := lt_of_lt_of_le one_pos hlo'
  have h1 : ∀ i, 1 ≤ z i := fun i => le_trans hlo' (hz (Fin.zero_le i))
  have hy : UnitHyp lc ld he hf cap low z := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hzh : c.zhi with
      | none => rw [hzh] at hhi; simp at hhi
      | some h =>
        rw [hzh] at hhi
        simp only [decide_eq_true_eq] at hhi
        have hb := hz2 h hzh
        have : (hf : ℝ) * h ≤ he * 28 := by exact_mod_cast hhi
        have hb' : z 0 * 28 ≤ h := by rw [le_div_iff₀ (by norm_num : (0:ℝ) < 28)] at hb; exact hb
        have hf0 : (0:ℝ) ≤ hf := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hb' hf0]
    · have : (lc : ℝ) * 28 ≤ c.zlo * ld := by exact_mod_cast hlc
      have hz1' : (c.zlo : ℝ) ≤ z 0 * 28 := by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 28)] at hz1; exact hz1
      have hd0 : (0:ℝ) ≤ ld := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hz1' hd0]
    · intro p hp
      rw [hp] at hcap
      cases hrh : b.rhi with
      | none => rw [hrh] at hcap; simp at hcap
      | some k =>
        rw [hrh] at hcap
        simp only [decide_eq_true_eq] at hcap
        have hb := hR.2 k hrh
        have : (k : ℝ) * p.2 ≤ p.1 * 9 := by exact_mod_cast hcap
        have hb' : z 1 ≤ k / 9 * z 0 := by
          have := (div_le_iff₀ z0).1 hb
          linarith
        have hp0 : (0:ℝ) ≤ p.2 := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hb' hp0]
    · intro p hp
      rw [hp] at hlow
      simp only [decide_eq_true_eq] at hlow
      have hb := hR.1
      have : (p.1 : ℝ) * 9 ≤ b.rlo * p.2 := by exact_mod_cast hlow
      have hb' : (b.rlo : ℝ) / 9 * z 0 ≤ z 1 := by
        have := (le_div_iff₀ z0).1 hb
        linarith
      have hp0 : (0:ℝ) ≤ p.2 := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hb' hp0]
  obtain ⟨win, hwin, s, hs1, hs2, hg⟩ :=
    good_of_cov_unit (S := unitS) (w := z) (c := G0) (ex := unitEx lc ld he hf cap low) rfl (by decide)
      hG0 hcov hz h1 (unitEx_sat h1 hy)
  have hH : (unitS.H : ℝ) = 17672 := by norm_num [Stmt.H, unitS, mkSt]
  have hw : win = (0, 2209, 15463) ∨ win = (0, 19881, 26433) := by
    simpa [unitS, mkSt] using hwin
  rcases hw with rfl | rfl
  · refine ⟨s, Or.inl ⟨?_, ?_⟩, fun i => hg i⟩
    · rw [hH] at hs1; push_cast at hs1; linarith
    · rw [hH] at hs2; push_cast at hs2; linarith
  · refine ⟨s, Or.inr ⟨?_, ?_⟩, fun i => hg i⟩
    · rw [hH] at hs1; push_cast at hs1; linarith
    · rw [hH] at hs2; push_cast at hs2; linarith

end Delta5.WorstTime.S7R.Ck
