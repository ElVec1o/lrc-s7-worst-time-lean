module

public import LRSpectrumFull.Delta5.WorstTime.S7.Slab
public import LRSpectrumFull.Delta5.WorstTime.S7R.RRootU

/-!
# S7R root bridge, slab statements

A covered root cell of a slab statement `mkSt true 6 h wins` (base runner `v_2`, five ratios `w_i`)
whose rows are base rows or the `M`/`N` rows gives `SlabStmt (zlo/28) (zhi/28) (RIn b)`, provided the
windows lie in the lap pieces of `[B/8, 7A/8]` (decided by `winsOKB`).
-/

@[expose] public section

open CoveringAtInfinity Set

namespace Delta5.WorstTime.S7R.Ck

open Delta5.WorstTime.S7 (Col Band Kind ZIn RIn SlabStmt)

def row6 (a0 a1 : Int) : List Int := [a0, a1, 0, 0, 0, 0]

lemma rowSat6 (x : Nat → ℝ) (a0 a1 : Int) (h : 0 ≤ (a0 : ℝ) * x 0 + a1 * x 1) :
    RowSat 6 x (packRow (row6 a0 a1)) := by
  apply rowSat_of_list
  simpa [row6, Finset.sum_range_succ] using h

/-- Extra rows of the slab ids at scale `q = 8h`: `M` (`w₁ ≤ he/hf`), `N` (`w₁ ≥ ne/nf`). -/
def slabEx (q : Int) (nn mm : Option (Nat × Nat)) : List (List Int) :=
  (match mm with | none => [] | some (e, f) => [row6 (-((f : Int) * q)) ((e : Int) * q)]) ++
  (match nn with | none => [] | some (e, f) => [row6 ((f : Int) * q) (-((e : Int) * q))])

def SlabHyp (nn mm : Option (Nat × Nat)) (w : Fin 5 → ℝ) : Prop :=
  (∀ p, mm = some p → (p.2 : ℝ) * w 0 ≤ p.1) ∧ (∀ p, nn = some p → (p.1 : ℝ) ≤ p.2 * w 0)

def slabSt (h : Nat) (hp : 0 < h) (wins : List (Nat × Int × Int)) : Stmt := mkSt true 6 h wins hp

lemma slab_n (h : Nat) (hp : 0 < h) (wins : List (Nat × Int × Int)) : (slabSt h hp wins).n = 6 := rfl

lemma pt_slab_vals (h : Nat) (hp : 0 < h) (wins : List (Nat × Int × Int)) (w : Fin 5 → ℝ) :
    pt (slabSt h hp wins) w 0 = 1 ∧ pt (slabSt h hp wins) w 1 = 1 / w 0 := by
  refine ⟨by simp [pt], ?_⟩
  have := pt_rho (S := slabSt h hp wins) (w := w) (by rw [slab_n]; norm_num) ⟨0, by rw [slab_n]; norm_num⟩
  simpa [rho] using this

lemma slabEx_sat (h : Nat) (hp : 0 < h) (wins : List (Nat × Int × Int)) {nn mm : Option (Nat × Nat)}
    {w : Fin 5 → ℝ} (h1 : ∀ i, 1 ≤ w i) (hy : SlabHyp nn mm w) :
    ∀ r ∈ slabEx ((slabSt h hp wins).H : Int) nn mm,
      RowSat (slabSt h hp wins).L (pt (slabSt h hp wins) w) (packRow r) := by
  obtain ⟨vals0, vals1⟩ := pt_slab_vals h hp wins w
  have w0 : 0 < w 0 := lt_of_lt_of_le one_pos (h1 0)
  have hq : (((slabSt h hp wins).H : ℕ) : ℝ) = 8 * h := by
    simp [slabSt, mkSt, Stmt.H]
  have hh0 : (0:ℝ) < h := by exact_mod_cast hp
  intro r hr
  have hL : (slabSt h hp wins).L = 6 := by simp [slabSt, mkSt, Stmt.L]
  rw [hL]
  simp only [slabEx, List.mem_append] at hr
  rcases hr with hm | hn
  · cases hmm : mm with
    | none => rw [hmm] at hm; simp at hm
    | some p =>
      rw [hmm] at hm
      simp only [List.mem_singleton] at hm
      subst hm
      have hp1 := hy.1 p hmm
      apply rowSat6; rw [vals0, vals1]; push_cast; rw [hq]
      have a : (p.2 : ℝ) ≤ p.1 * (1 / w 0) := by
        rw [← div_eq_mul_one_div, le_div_iff₀ w0]; linarith [hp1]
      nlinarith [a]
  · cases hnn : nn with
    | none => rw [hnn] at hn; simp at hn
    | some p =>
      rw [hnn] at hn
      simp only [List.mem_singleton] at hn
      subst hn
      have hp1 := hy.2 p hnn
      apply rowSat6; rw [vals0, vals1]; push_cast; rw [hq]
      have a : (p.1 : ℝ) * (1 / w 0) ≤ p.2 := by
        rw [← div_eq_mul_one_div, div_le_iff₀ w0]; linarith [hp1]
      nlinarith [a]

/-- The window pieces lie in a lap `[r + 1/8, r + 7/8]` and in `[B/8, 7A/8]` (`A = zlo/28`, `B = zhi/28`). -/
def winOKB (h zlo zhi : Nat) (w : Nat × Int × Int) : Bool :=
  decide (w.1 = 0) && decide ((zhi : Int) * h ≤ 28 * w.2.1) && decide (4 * w.2.2 ≤ (zlo : Int) * h) &&
  decide ((w.2.1 / (8 * h)) * (8 * h) + h ≤ w.2.1) && decide (w.2.2 ≤ (w.2.1 / (8 * h)) * (8 * h) + 7 * h)

def slabNumB (c : Col) (b : Band) (h : Nat) (wins : List (Nat × Int × Int)) (zhi : Nat)
    (nn mm : Option (Nat × Nat)) : Bool :=
  decide (c.zhi = some zhi) && wins.all (winOKB h c.zlo zhi) &&
  (match nn with | none => true | some p => decide (p.1 * 9 ≤ b.rlo * p.2)) &&
  (match mm with
    | none => true
    | some p => match b.rhi with | some k => decide (k * p.2 ≤ p.1 * 9) | none => false)

theorem slab_of_cov (c : Col) (b : Band) (h : Nat) (hp : 0 < h) (wins : List (Nat × Int × Int)) (zhi : Nat)
    (nn mm : Option (Nat × Nat)) (hnum : slabNumB c b h wins zhi nn mm = true) (G0 : List (List Int))
    (hG0 : ∀ r ∈ G0, r ∈ baseRows (slabSt h hp wins) ++ slabEx ((slabSt h hp wins).H : Int) nn mm)
    (hcov : Cov (slabSt h hp wins) G0) :
    SlabStmt ((c.zlo : ℝ) / 28) ((zhi : ℝ) / 28) (RIn b) := by
  intro w hw hw1 hR
  unfold slabNumB at hnum
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnum
  obtain ⟨⟨⟨hzh, hwins⟩, hN⟩, hM⟩ := hnum
  have h1 : ∀ i, 1 ≤ w i := fun i => le_trans hw1 (hw (Fin.zero_le i))
  have w0 : 0 < w 0 := lt_of_lt_of_le one_pos hw1
  have hy : SlabHyp nn mm w := by
    refine ⟨?_, ?_⟩
    · intro p hp'
      rw [hp'] at hM
      cases hrh : b.rhi with
      | none => rw [hrh] at hM; simp at hM
      | some k =>
        rw [hrh] at hM
        simp only [decide_eq_true_eq] at hM
        have hb := hR.2 k hrh
        have : (k : ℝ) * p.2 ≤ p.1 * 9 := by exact_mod_cast hM
        have hp0 : (0:ℝ) ≤ p.2 := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hb hp0]
    · intro p hp'
      rw [hp'] at hN
      simp only [decide_eq_true_eq] at hN
      have hb := hR.1
      have : (p.1 : ℝ) * 9 ≤ b.rlo * p.2 := by exact_mod_cast hN
      have hp0 : (0:ℝ) ≤ p.2 := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hb hp0]
  obtain ⟨win, hwin, s, hs1, hs2, hg⟩ :=
    good_of_cov_unit (S := slabSt h hp wins) (w := w) (c := G0) (ex := slabEx ((slabSt h hp wins).H : Int) nn mm)
      rfl (by rw [slab_n]; norm_num) hG0 hcov hw h1 (slabEx_sat h hp wins h1 hy)
  have hwo := hwins win (by simpa [slabSt, mkSt] using hwin)
  unfold winOKB at hwo
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwo
  obtain ⟨⟨⟨⟨h0, hB⟩, hA⟩, hr1⟩, hr2⟩ := hwo
  have hh0 : (0:ℝ) < h := by exact_mod_cast hp
  have hH : ((slabSt h hp wins).H : ℝ) = 8 * h := by simp [slabSt, mkSt, Stmt.H]
  rw [hH] at hs1 hs2
  set r : ℤ := win.2.1 / (8 * h) with hr
  have hB' : (zhi : ℝ) * h ≤ 28 * (win.2.1 : ℝ) := by exact_mod_cast hB
  have hA' : 4 * (win.2.2 : ℝ) ≤ c.zlo * h := by exact_mod_cast hA
  have hr1' : (r : ℝ) * (8 * h) + h ≤ win.2.1 := by exact_mod_cast hr1
  have hr2' : (win.2.2 : ℝ) ≤ r * (8 * h) + 7 * h := by exact_mod_cast hr2
  refine ⟨s, r, ?_, ?_, ?_, ?_, fun i => hg i⟩
  · -- B/8 ≤ s
    have : (zhi : ℝ) / 28 / 8 ≤ (win.2.1 : ℝ) / (8 * h) := by
      rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  · have : (win.2.2 : ℝ) / (8 * h) ≤ 7 * ((c.zlo : ℝ) / 28) / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have : 7 * ((c.zlo : ℝ) / 28) / 8 * (8 * h) = c.zlo * h / 4 := by ring
      rw [this]; linarith
    linarith
  · have : (r : ℝ) + 1 / 8 ≤ (win.2.1 : ℝ) / (8 * h) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  · have : (win.2.2 : ℝ) / (8 * h) ≤ r + 7 / 8 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

end Delta5.WorstTime.S7R.Ck
