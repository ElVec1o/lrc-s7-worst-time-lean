module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-
  Theorem T: the worst first lonely time at low levels.
  BUILT 2026-12-23: elaborates, no sorry, axioms propext/Classical.choice/Quot.sound (theorem_T, lonely_before, cascade).
  Paper proof: ../theorem_T.tex.  Mathlib only.

  For d >= 2, 0 < δ < 1 and R^d <= (2-δ)/(1-δ), R = (1+δ)/(1-δ):
    upper : every z in [1,∞)^d has a lonely time t with δ <= t < δ R^d;
    lower : for every T < δ R^d some z in [1,∞)^d has no lonely time in [0,T].
  Logarithmic time is used: the measure du/u becomes Lebesgue measure.
-/

@[expose] public section

open MeasureTheory Set

namespace LonelyTime

/-- `u` is at distance at least `δ` from the nearest integer. -/
def Good (δ u : ℝ) : Prop := δ ≤ |u - round u|

/-- Ratio of the first arc. -/
noncomputable def R (δ : ℝ) : ℝ := (1 + δ) / (1 - δ)

/-- Logarithms of the points at distance `< δ` from a positive integer. -/
def Bad (δ : ℝ) : Set ℝ :=
  {y | ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) - δ < Real.exp y ∧ Real.exp y < k + δ}

lemma isOpen_Bad (δ : ℝ) : IsOpen (Bad δ) := by
  have e : Bad δ = ⋃ k : ℕ, ⋃ _ : 1 ≤ k,
      ({y : ℝ | (k : ℝ) - δ < Real.exp y} ∩ {y : ℝ | Real.exp y < (k : ℝ) + δ}) := by
    ext y
    simp only [Bad, mem_setOf_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [e]
  refine isOpen_iUnion fun k => isOpen_iUnion fun _ => ?_
  exact (isOpen_lt continuous_const Real.continuous_exp).inter
    (isOpen_lt Real.continuous_exp continuous_const)

lemma one_lt_R {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 1 < R δ := by
  unfold R
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma logR_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < Real.log (R δ) :=
  Real.log_pos (one_lt_R h0 h1)

/-! ### Length of one arc -/

/-- The `k`-th arc has logarithmic length at most `log R / k`. -/
lemma arc_log {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + δ) - Real.log ((k : ℝ) - δ) ≤ Real.log (R δ) * (1 / (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hx0 : 0 < δ / k := by positivity
  have hxle : δ / k ≤ δ := div_le_self h0.le hk1
  have hd : (k : ℝ) * (δ / k) = δ := mul_div_cancel₀ δ hk0.ne'
  have e1 : Real.log ((k : ℝ) + δ) - Real.log ((k : ℝ) - δ)
      = Real.log (1 + δ / k) - Real.log (1 - δ / k) := by
    have a1 : (k : ℝ) + δ = k * (1 + δ / k) := by linear_combination -hd
    have a2 : (k : ℝ) - δ = k * (1 - δ / k) := by linear_combination hd
    have n1 : (1 + δ / k : ℝ) ≠ 0 := by linarith
    have n2 : (1 - δ / k : ℝ) ≠ 0 := by
      have : (0 : ℝ) < 1 - δ / k := by linarith
      exact this.ne'
    rw [a1, a2, Real.log_mul hk0.ne' n1, Real.log_mul hk0.ne' n2]
    ring
  have e2 : Real.log (R δ) = Real.log (1 + δ) - Real.log (1 - δ) := by
    unfold R
    exact Real.log_div (by linarith) (by linarith)
  have s1 := Real.hasSum_log_sub_log_of_abs_lt_one (x := δ / k)
    (by rw [abs_of_pos hx0]; linarith)
  have s2 := (Real.hasSum_log_sub_log_of_abs_lt_one (x := δ)
    (by rw [abs_of_pos h0]; exact h1)).mul_right (1 / (k : ℝ))
  rw [e1, e2]
  refine hasSum_le (fun n => ?_) s1 s2
  have p1 : (δ / k) ^ (2 * n + 1) ≤ δ ^ (2 * n + 1) * (1 / (k : ℝ)) := by
    have q1 : (δ / k) ^ (2 * n) ≤ δ ^ (2 * n) := pow_le_pow_left₀ hx0.le hxle _
    calc (δ / k) ^ (2 * n + 1) = (δ / k) ^ (2 * n) * (δ / k) := pow_succ _ _
      _ ≤ δ ^ (2 * n) * (δ / k) := mul_le_mul_of_nonneg_right q1 hx0.le
      _ = δ ^ (2 * n + 1) * (1 / (k : ℝ)) := by rw [pow_succ]; ring
  have c0 : (0 : ℝ) ≤ 2 * (1 / (2 * (n : ℝ) + 1)) := by positivity
  calc (2 : ℝ) * (1 / (2 * (n : ℝ) + 1)) * (δ / k) ^ (2 * n + 1)
      ≤ 2 * (1 / (2 * (n : ℝ) + 1)) * (δ ^ (2 * n + 1) * (1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left p1 c0
    _ = 2 * (1 / (2 * (n : ℝ) + 1)) * δ ^ (2 * n + 1) * (1 / (k : ℝ)) := by ring

/-! ### The harmonic block -/

lemma harm_log (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : m ≤ n) :
    ∑ j ∈ Finset.Icc (m + 1) n, (1 : ℝ) / (j : ℝ) ≤ Real.log n - Real.log m := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
    rw [Real.log_div hn1.ne' hn0.ne', inv_div] at h
    have e : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [e] at h
    push_cast
    linarith

lemma harm_block {k : ℕ} (hk : 3 ≤ k) :
    ∑ j ∈ Finset.Icc k ((9 * k - 2) / 4), (1 : ℝ) / (j : ℝ) ≤ 1 := by
  rcases Nat.lt_or_ge k 5 with h5 | h5
  · have h34 : k = 3 ∨ k = 4 := by omega
    rcases h34 with rfl | rfl
    · have e : Finset.Icc 3 ((9 * 3 - 2) / 4) = ({3, 4, 5, 6} : Finset ℕ) := by decide
      rw [e]
      norm_num
    · have e : Finset.Icc 4 ((9 * 4 - 2) / 4) = ({4, 5, 6, 7, 8} : Finset ℕ) := by decide
      rw [e]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 4 ≤ m := by omega
    set n := (9 * (m + 1) - 2) / 4 with hn
    have hn4 : 4 * n ≤ 9 * m + 7 := by omega
    have hmn : m ≤ n := by omega
    have h := harm_log m (by omega) n hmn
    have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hnR : (4 : ℝ) * n ≤ 9 * m + 7 := by exact_mod_cast hn4
    have hm0 : (0 : ℝ) < m := by linarith
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hlog : Real.log n - Real.log m ≤ 1 := by
      rw [← Real.log_div hn0.ne' hm0.ne', Real.log_le_iff_le_exp (by positivity)]
      have he := Real.exp_one_gt_d9
      have : (n : ℝ) / m ≤ 2.7 := by
        rw [div_le_iff₀ hm0]
        linarith
      linarith
    linarith

/-! ### Sliding the window -/

lemma slide_gap {δ L y y' : ℝ} (hy : y ≤ y') (hg : ∀ w, y ≤ w → w < y' → w ∉ Bad δ) :
    volume (Bad δ ∩ Ico y (y + L)) ≤ volume (Bad δ ∩ Ico y' (y' + L)) := by
  refine measure_mono ?_
  rintro w ⟨hw, h1, h2⟩
  refine ⟨hw, ?_, by linarith⟩
  by_contra hc
  exact hg w h1 (not_le.mp hc) hw

lemma slide_arc {δ L y y' : ℝ} (hy : y' ≤ y) (hb : Ioo y' y ⊆ Bad δ) :
    volume (Bad δ ∩ Ico y (y + L)) ≤ volume (Bad δ ∩ Ico y' (y' + L)) := by
  rcases le_or_gt y (y' + L) with hc | hc
  · have h1 : volume (Bad δ ∩ Ico y (y + L))
        ≤ ENNReal.ofReal (y - y') + volume (Bad δ ∩ Ico y (y' + L)) := by
      have hsub : Bad δ ∩ Ico y (y + L)
          ⊆ Ico (y' + L) (y + L) ∪ (Bad δ ∩ Ico y (y' + L)) := by
        rintro w ⟨hw, h1, h2⟩
        rcases lt_or_ge w (y' + L) with h | h
        · exact Or.inr ⟨hw, h1, h⟩
        · exact Or.inl ⟨h, h2⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [Real.volume_Ico]
      have : y + L - (y' + L) = y - y' := by ring
      rw [this]
    have h2 : ENNReal.ofReal (y - y') + volume (Bad δ ∩ Ico y (y' + L))
        ≤ volume (Bad δ ∩ Ico y' (y' + L)) := by
      have hdis : Disjoint (Ioo y' y) (Bad δ ∩ Ico y (y' + L)) := by
        rw [Set.disjoint_left]
        rintro w ⟨_, h1⟩ ⟨_, h2, _⟩
        linarith
      have hm : MeasurableSet (Bad δ ∩ Ico y (y' + L)) :=
        (isOpen_Bad δ).measurableSet.inter measurableSet_Ico
      rw [← Real.volume_Ioo, ← measure_union hdis hm]
      refine measure_mono ?_
      rintro w (hw | ⟨hw, h1, h2⟩)
      · exact ⟨hb hw, hw.1.le, lt_of_lt_of_le hw.2 hc⟩
      · exact ⟨hw, hy.trans h1, h2⟩
    exact h1.trans h2
  · have h1 : volume (Bad δ ∩ Ico y (y + L)) ≤ ENNReal.ofReal L := by
      refine (measure_mono inter_subset_right).trans ?_
      rw [Real.volume_Ico]
      have : y + L - y = L := by ring
      rw [this]
    have h2 : ENNReal.ofReal L ≤ volume (Bad δ ∩ Ico y' (y' + L)) := by
      have e : volume (Ioo y' (y' + L)) = ENNReal.ofReal L := by
        rw [Real.volume_Ioo]
        have : y' + L - y' = L := by ring
        rw [this]
      rw [← e]
      refine measure_mono ?_
      intro w hw
      exact ⟨hb ⟨hw.1, hw.2.trans hc⟩, hw.1.le, hw.2⟩
    exact h1.trans h2

/-! ### Windows that start at the left end of an arc -/

/-- The `j`-th arc in logarithmic time. -/
noncomputable def arc (δ : ℝ) (j : ℕ) : Set ℝ :=
  Ioo (Real.log ((j : ℝ) - δ)) (Real.log ((j : ℝ) + δ))

lemma mem_arc {δ w : ℝ} {j : ℕ} (h1 : (j : ℝ) - δ < Real.exp w) (h2 : Real.exp w < j + δ)
    (hj : 0 < (j : ℝ) - δ) : w ∈ arc δ j := by
  have hj2 : 0 < (j : ℝ) + δ := (Real.exp_pos w).trans h2
  exact ⟨(Real.log_lt_iff_lt_exp hj).2 h1, (Real.lt_log_iff_exp_lt hj2).2 h2⟩

lemma volume_arc_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {j : ℕ} (hj : 1 ≤ j) :
    volume (arc δ j) ≤ ENNReal.ofReal (Real.log (R δ) * (1 / (j : ℝ))) := by
  unfold arc
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_le_ofReal (arc_log h0 h1 hj)

lemma base_window {δ L : ℝ} (h0 : 0 < δ) (h5 : δ ≤ 1 / 5)
    (hL : Real.exp L ≤ (2 - δ) / (1 - δ)) {k : ℕ} (hk : 1 ≤ k) :
    volume (Bad δ ∩ Ico (Real.log ((k : ℝ) - δ)) (Real.log ((k : ℝ) - δ) + L))
      ≤ ENNReal.ofReal (Real.log (R δ)) := by
  have h1 : δ < 1 := by linarith
  have hd1 : (0 : ℝ) < 1 - δ := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd : (0 : ℝ) < (k : ℝ) - δ := by linarith
  -- a bad point of the window lies in an arc `j ≥ k` with `(j-δ)(1-δ) < (k-δ)(2-δ)`
  have key : ∀ w ∈ Bad δ ∩ Ico (Real.log ((k : ℝ) - δ)) (Real.log ((k : ℝ) - δ) + L),
      Real.exp w * (1 - δ) < ((k : ℝ) - δ) * (2 - δ) ∧
      ∃ j : ℕ, k ≤ j ∧ (j : ℝ) - δ < Real.exp w ∧ Real.exp w < j + δ := by
    rintro w ⟨⟨j, hj, hj1, hj2⟩, hw1, hw2⟩
    have a1 : (k : ℝ) - δ ≤ Real.exp w := (Real.log_le_iff_le_exp hkd).1 hw1
    have a2 : Real.exp w < ((k : ℝ) - δ) * Real.exp L := by
      have := Real.exp_lt_exp.2 hw2
      rwa [Real.exp_add, Real.exp_log hkd] at this
    have a3 : Real.exp L * (1 - δ) ≤ 2 - δ := (le_div_iff₀ hd1).1 hL
    refine ⟨?_, j, ?_, hj1, hj2⟩
    · calc Real.exp w * (1 - δ) < ((k : ℝ) - δ) * Real.exp L * (1 - δ) :=
            mul_lt_mul_of_pos_right a2 hd1
        _ = ((k : ℝ) - δ) * (Real.exp L * (1 - δ)) := by ring
        _ ≤ ((k : ℝ) - δ) * (2 - δ) := mul_le_mul_of_nonneg_left a3 hkd.le
    · have : (k : ℝ) < (j : ℝ) + 1 := by linarith
      have : k < j + 1 := by exact_mod_cast this
      omega
  have hcase : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hcase with rfl | rfl | hk3
  · -- k = 1 : only arc 1
    have hsub : Bad δ ∩ Ico (Real.log (((1 : ℕ) : ℝ) - δ)) (Real.log (((1 : ℕ) : ℝ) - δ) + L)
        ⊆ arc δ 1 := by
      intro w hw
      obtain ⟨b1, j, hj, hj1, hj2⟩ := key w hw
      have hj' : j = 1 := by
        by_contra hne
        have h2 : 2 ≤ j := by omega
        have h2R : (2 : ℝ) ≤ j := by exact_mod_cast h2
        have : (2 - δ) * (1 - δ) < Real.exp w * (1 - δ) :=
          mul_lt_mul_of_pos_right (by linarith) hd1
        push_cast at b1
        nlinarith
      subst hj'
      exact mem_arc hj1 hj2 hkd
    refine (measure_mono hsub).trans ((volume_arc_le h0 h1 le_rfl).trans ?_)
    simp
  · -- k = 2 : arcs 2, 3 and the beginning of arc 4
    set e : ℝ := (2 - δ) * (2 - δ) / (1 - δ) with he
    have he0 : 0 < e := by
      have : (0 : ℝ) < 2 - δ := by linarith
      positivity
    have h4 : (0 : ℝ) < 4 - δ := by linarith
    have hge : 4 - δ ≤ e := by
      rw [he, le_div_iff₀ hd1]
      nlinarith
    have hsub : Bad δ ∩ Ico (Real.log (((2 : ℕ) : ℝ) - δ)) (Real.log (((2 : ℕ) : ℝ) - δ) + L)
        ⊆ arc δ 2 ∪ (arc δ 3 ∪ Ioo (Real.log (4 - δ)) (Real.log e)) := by
      intro w hw
      obtain ⟨b1, j, hj, hj1, hj2⟩ := key w hw
      push_cast at b1
      have b2 : Real.exp w < e := by
        rw [he, lt_div_iff₀ hd1]
        exact b1
      have hj5 : j < 5 := by
        by_contra hne
        have h5' : 5 ≤ j := by omega
        have h5R : (5 : ℝ) ≤ j := by exact_mod_cast h5'
        have : (5 - δ) * (1 - δ) < Real.exp w * (1 - δ) :=
          mul_lt_mul_of_pos_right (by linarith) hd1
        nlinarith
      have hj3 : j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj3 with rfl | rfl | rfl
      · exact Or.inl (mem_arc hj1 hj2 hkd)
      · exact Or.inr (Or.inl (mem_arc hj1 hj2 (by push_cast; linarith)))
      · refine Or.inr (Or.inr ⟨?_, (Real.lt_log_iff_exp_lt he0).2 b2⟩)
        rw [Real.log_lt_iff_lt_exp h4]
        push_cast at hj1
        exact hj1
    have p2 : (0 : ℝ) < 2 - δ := by linarith
    have p2' : (0 : ℝ) < 2 + δ := by linarith
    have p3 : (0 : ℝ) < 3 - δ := by linarith
    have p3' : (0 : ℝ) < 3 + δ := by linarith
    have p1' : (0 : ℝ) < 1 + δ := by linarith
    have l2 : 0 ≤ Real.log (2 + δ) - Real.log (2 - δ) :=
      sub_nonneg.2 (Real.log_le_log p2 (by linarith))
    have l3 : 0 ≤ Real.log (3 + δ) - Real.log (3 - δ) :=
      sub_nonneg.2 (Real.log_le_log p3 (by linarith))
    have l4 : 0 ≤ Real.log e - Real.log (4 - δ) := sub_nonneg.2 (Real.log_le_log h4 hge)
    have v2 : volume (arc δ 2) = ENNReal.ofReal (Real.log (2 + δ) - Real.log (2 - δ)) := by
      unfold arc
      rw [Real.volume_Ioo]
      norm_num
    have v3 : volume (arc δ 3) = ENNReal.ofReal (Real.log (3 + δ) - Real.log (3 - δ)) := by
      unfold arc
      rw [Real.volume_Ioo]
      norm_num
    have total : (Real.log (2 + δ) - Real.log (2 - δ)) +
        ((Real.log (3 + δ) - Real.log (3 - δ)) + (Real.log e - Real.log (4 - δ)))
        ≤ Real.log (R δ) := by
      have le1 : Real.log e = Real.log (2 - δ) + Real.log (2 - δ) - Real.log (1 - δ) := by
        rw [he, Real.log_div (mul_pos p2 p2).ne' hd1.ne', Real.log_mul p2.ne' p2.ne']
      have le2 : Real.log (R δ) = Real.log (1 + δ) - Real.log (1 - δ) := by
        unfold R
        exact Real.log_div p1'.ne' hd1.ne'
      have poly : (2 + δ) * (3 + δ) * (2 - δ) ≤ (1 + δ) * (3 - δ) * (4 - δ) := by
        have : 0 ≤ δ * (1 - δ) * (1 - 2 * δ) :=
          mul_nonneg (mul_nonneg h0.le hd1.le) (by linarith)
        nlinarith
      have lp := Real.log_le_log (by positivity) poly
      rw [Real.log_mul (by positivity) p2.ne', Real.log_mul p2'.ne' p3'.ne',
        Real.log_mul (by positivity) h4.ne', Real.log_mul p1'.ne' p3.ne'] at lp
      rw [le1, le2]
      linarith
    calc volume (Bad δ ∩ Ico (Real.log (((2 : ℕ) : ℝ) - δ)) (Real.log (((2 : ℕ) : ℝ) - δ) + L))
        ≤ volume (arc δ 2 ∪ (arc δ 3 ∪ Ioo (Real.log (4 - δ)) (Real.log e))) :=
          measure_mono hsub
      _ ≤ volume (arc δ 2) + (volume (arc δ 3) + volume (Ioo (Real.log (4 - δ)) (Real.log e))) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = ENNReal.ofReal ((Real.log (2 + δ) - Real.log (2 - δ)) +
            ((Real.log (3 + δ) - Real.log (3 - δ)) + (Real.log e - Real.log (4 - δ)))) := by
          rw [v2, v3, Real.volume_Ioo, ← ENNReal.ofReal_add l3 l4,
            ← ENNReal.ofReal_add l2 (add_nonneg l3 l4)]
      _ ≤ ENNReal.ofReal (Real.log (R δ)) := ENNReal.ofReal_le_ofReal total
  · -- k ≥ 3 : full arcs k, …, (9k-2)/4
    have hsub : Bad δ ∩ Ico (Real.log ((k : ℝ) - δ)) (Real.log ((k : ℝ) - δ) + L)
        ⊆ ⋃ j ∈ Finset.Icc k ((9 * k - 2) / 4), arc δ j := by
      intro w hw
      obtain ⟨b1, j, hj, hj1, hj2⟩ := key w hw
      have hjk : (k : ℝ) ≤ j := by exact_mod_cast hj
      have hlt : (4 : ℝ) * j < 9 * k - 1 := by
        have c1 : ((j : ℝ) - δ) * (1 - δ) < ((k : ℝ) - δ) * (2 - δ) :=
          (mul_lt_mul_of_pos_right hj1 hd1).trans b1
        have c2 : 0 ≤ ((k : ℝ) - 1) * (1 - 5 * δ) := mul_nonneg (by linarith) (by linarith)
        have c3 : (4 * (j : ℝ)) * (1 - δ) < (9 * k - 1) * (1 - δ) := by nlinarith
        exact lt_of_mul_lt_mul_right c3 hd1.le
      have hltN : 4 * j + 1 < 9 * k := by
        have : (4 : ℝ) * j + 1 < 9 * k := by linarith
        exact_mod_cast this
      simp only [mem_iUnion, exists_prop]
      exact ⟨j, Finset.mem_Icc.2 ⟨hj, by omega⟩, mem_arc hj1 hj2 (by linarith)⟩
    have hlog := (logR_pos h0 h1).le
    calc volume (Bad δ ∩ Ico (Real.log ((k : ℝ) - δ)) (Real.log ((k : ℝ) - δ) + L))
        ≤ volume (⋃ j ∈ Finset.Icc k ((9 * k - 2) / 4), arc δ j) := measure_mono hsub
      _ ≤ ∑ j ∈ Finset.Icc k ((9 * k - 2) / 4), volume (arc δ j) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.Icc k ((9 * k - 2) / 4),
            ENNReal.ofReal (Real.log (R δ) * (1 / (j : ℝ))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := (Finset.mem_Icc.1 hj).1
          exact volume_arc_le h0 h1 (by omega)
      _ = ENNReal.ofReal (∑ j ∈ Finset.Icc k ((9 * k - 2) / 4),
            Real.log (R δ) * (1 / (j : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _
          exact mul_nonneg hlog (by positivity)
      _ ≤ ENNReal.ofReal (Real.log (R δ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          calc Real.log (R δ) * ∑ j ∈ Finset.Icc k ((9 * k - 2) / 4), (1 : ℝ) / (j : ℝ)
              ≤ Real.log (R δ) * 1 := mul_le_mul_of_nonneg_left (harm_block hk3) hlog
            _ = Real.log (R δ) := mul_one _

/-- **Window lemma.** Every window of ratio at most `(2-δ)/(1-δ)` that starts at or after `δ`
contains bad logarithmic measure at most `log R`. -/
lemma window {δ L y : ℝ} (h0 : 0 < δ) (h5 : δ ≤ 1 / 5)
    (hL : Real.exp L ≤ (2 - δ) / (1 - δ)) (hy : δ ≤ Real.exp y) :
    volume (Bad δ ∩ Ico y (y + L)) ≤ ENNReal.ofReal (Real.log (R δ)) := by
  by_cases hb : y ∈ Bad δ
  · obtain ⟨k, hk, hk1, hk2⟩ := hb
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkd : (0 : ℝ) < (k : ℝ) - δ := by linarith
    refine (slide_arc (y' := Real.log ((k : ℝ) - δ)) ?_ ?_).trans (base_window h0 h5 hL hk)
    · exact ((Real.log_lt_iff_lt_exp hkd).2 hk1).le
    · intro w hw
      exact ⟨k, hk, (Real.log_lt_iff_lt_exp hkd).1 hw.1, (Real.exp_lt_exp.2 hw.2).trans hk2⟩
  · set k := ⌈Real.exp y + δ⌉₊ with hkdef
    have hpos : 0 < Real.exp y + δ := by positivity
    have hk : 1 ≤ k := Nat.ceil_pos.2 hpos
    have hle : Real.exp y + δ ≤ k := Nat.le_ceil _
    have hlt : (k : ℝ) < Real.exp y + δ + 1 := Nat.ceil_lt_add_one hpos.le
    have hkd : (0 : ℝ) < (k : ℝ) - δ := by
      have := Real.exp_pos y
      linarith
    refine (slide_gap (y' := Real.log ((k : ℝ) - δ)) ?_ ?_).trans (base_window h0 h5 hL hk)
    · rw [Real.le_log_iff_exp_le hkd]
      linarith
    · rintro w hw1 hw2 ⟨j, hj, hj1, hj2⟩
      have c1 : Real.exp w < (k : ℝ) - δ := (Real.lt_log_iff_exp_lt hkd).1 hw2
      have c2 : Real.exp y ≤ Real.exp w := Real.exp_le_exp.2 hw1
      have c3 : (j : ℝ) < k := by linarith
      have c4 : j + 1 ≤ k := by
        have : j < k := by exact_mod_cast c3
        omega
      have c5 : (j : ℝ) + 1 ≤ k := by exact_mod_cast c4
      exact hb ⟨j, hj, by linarith, by linarith⟩

/-! ### From `Good` to `Bad` -/

lemma mem_Bad_of_not_good {δ y : ℝ} (hy : δ ≤ Real.exp y) (h : ¬ Good δ (Real.exp y)) :
    y ∈ Bad δ := by
  unfold Good at h
  have h' := abs_lt.1 (not_le.1 h)
  have hpos : (0 : ℝ) < (round (Real.exp y) : ℝ) := by linarith [h'.2]
  have hposZ : 0 < round (Real.exp y) := by exact_mod_cast hpos
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hposZ.le
  have hkR : (round (Real.exp y) : ℝ) = (k : ℝ) := by
    rw [hk]
    push_cast
    rfl
  rw [hkR] at h'
  refine ⟨k, ?_, by linarith [h'.1], by linarith [h'.2]⟩
  omega

lemma good_of_mem {δ t : ℝ} (h1 : δ ≤ t) (h2 : t ≤ 1 - δ) : Good δ t := by
  unfold Good
  rcases le_or_gt (round t) 0 with h | h
  · have : (round t : ℝ) ≤ 0 := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have h' : (1 : ℤ) ≤ round t := by omega
    have : (1 : ℝ) ≤ (round t : ℝ) := by exact_mod_cast h'
    exact le_trans (by linarith) (neg_le_abs _)

lemma not_good_of_abs {δ u : ℝ} (n : ℤ) (h : |u - n| < δ) : ¬ Good δ u := by
  unfold Good
  exact not_le.2 ((round_le u n).trans_lt h)

/-! ### Range of `δ` -/

lemma delta_le_fifth {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {d : ℕ} (hd : 2 ≤ d)
    (hS : R δ ^ d ≤ (2 - δ) / (1 - δ)) : δ ≤ 1 / 5 := by
  have hd1 : (0 : ℝ) < 1 - δ := by linarith
  have h2 : R δ ^ 2 ≤ (2 - δ) / (1 - δ) :=
    (pow_le_pow_right₀ (one_lt_R h0 h1).le hd).trans hS
  have e : R δ * (1 - δ) = 1 + δ := by
    unfold R
    exact div_mul_cancel₀ _ hd1.ne'
  have h3 : R δ ^ 2 * (1 - δ) ≤ 2 - δ := (le_div_iff₀ hd1).1 h2
  have h4 : (1 + δ) ^ 2 ≤ (2 - δ) * (1 - δ) := by
    calc (1 + δ) ^ 2 = R δ ^ 2 * (1 - δ) * (1 - δ) := by rw [← e]; ring
      _ ≤ (2 - δ) * (1 - δ) := mul_le_mul_of_nonneg_right h3 hd1.le
  nlinarith

lemma delta_mul_le {δ : ℝ} (h0 : 0 < δ) (h5 : δ ≤ 1 / 5) :
    δ * ((2 - δ) / (1 - δ)) ≤ 1 - δ := by
  have hd1 : (0 : ℝ) < 1 - δ := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hd1]
  nlinarith

/-! ### Upper bound -/

/-- **Theorem T, upper half.** -/
theorem lonely_before {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hS : R δ ^ d ≤ (2 - δ) / (1 - δ)) (z : Fin d → ℝ) (hz : ∀ i, 1 ≤ z i) :
    ∃ t, δ ≤ t ∧ t < δ * R δ ^ d ∧ Good δ t ∧ ∀ i, Good δ (t * z i) := by
  classical
  have h5 := delta_le_fifth h0 h1 hd hS
  have hR := one_lt_R h0 h1
  have hRd : (0 : ℝ) < R δ ^ d := pow_pos (by linarith) d
  have hlogR := logR_pos h0 h1
  set ℓ := Real.log (R δ) with hℓ
  set L := (d : ℝ) * ℓ with hLdef
  have hexpL : Real.exp L = R δ ^ d := by
    rw [hLdef, hℓ, ← Real.log_pow, Real.exp_log hRd]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hLgt : ℓ < L := by rw [hLdef]; nlinarith
  have hL0 : 0 < L := hlogR.trans hLgt
  by_contra hcon
  push Not at hcon
  set x := Real.log δ with hx
  have hexpx : Real.exp x = δ := Real.exp_log h0
  set I : Set ℝ := Ioo x (x + L) with hI
  let E : Fin d → Set ℝ := fun i => (fun s => s + Real.log (z i)) ⁻¹' (Bad δ) ∩ I
  have hz0 : ∀ i, 0 < z i := fun i => lt_of_lt_of_le one_pos (hz i)
  have hEo : ∀ i, IsOpen (E i) := fun i =>
    ((isOpen_Bad δ).preimage (continuous_id.add continuous_const)).inter isOpen_Ioo
  have hEv : ∀ i, volume (E i) ≤ ENNReal.ofReal ℓ := by
    intro i
    have hsub : E i ⊆ (fun s => s + Real.log (z i)) ⁻¹'
        (Bad δ ∩ Ico (x + Real.log (z i)) (x + Real.log (z i) + L)) := by
      rintro s ⟨hs1, hs2, hs3⟩
      refine ⟨hs1, ?_, ?_⟩
      · show x + Real.log (z i) ≤ s + Real.log (z i)
        linarith
      · show s + Real.log (z i) < x + Real.log (z i) + L
        linarith
    refine (measure_mono hsub).trans ?_
    rw [measure_preimage_add_right]
    refine window h0 h5 (by rw [hexpL]; exact hS) ?_
    rw [Real.exp_add, hexpx, Real.exp_log (hz0 i)]
    nlinarith [hz i]
  have hcov : ∀ s ∈ I, ∃ i, s ∈ E i := by
    intro s hs
    have t1 : δ ≤ Real.exp s := by
      rw [← hexpx]
      exact Real.exp_le_exp.2 hs.1.le
    have t2 : Real.exp s < δ * R δ ^ d := by
      have := Real.exp_lt_exp.2 hs.2
      rwa [Real.exp_add, hexpx, hexpL] at this
    have t3 : Real.exp s ≤ 1 - δ :=
      t2.le.trans ((mul_le_mul_of_nonneg_left hS h0.le).trans (delta_mul_le h0 h5))
    obtain ⟨i, hi⟩ := hcon (Real.exp s) t1 t2 (good_of_mem t1 t3)
    have e : Real.exp s * z i = Real.exp (s + Real.log (z i)) := by
      rw [Real.exp_add, Real.exp_log (hz0 i)]
    refine ⟨i, ?_, hs⟩
    show s + Real.log (z i) ∈ Bad δ
    rw [e] at hi
    refine mem_Bad_of_not_good ?_ hi
    rw [← e]
    nlinarith [hz i, Real.exp_pos s]
  have hmid : x + L / 2 ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨i₀, hi₀⟩ := hcov _ hmid
  let V : Set ℝ := ⋃ i ∈ Finset.univ.erase i₀, E i
  have hVo : IsOpen V := isOpen_biUnion fun i _ => hEo i
  have hsubI : I ⊆ E i₀ ∪ V := by
    intro s hs
    obtain ⟨i, hi⟩ := hcov s hs
    by_cases hii : i = i₀
    · subst hii
      exact Or.inl hi
    · refine Or.inr ?_
      show s ∈ ⋃ i ∈ Finset.univ.erase i₀, E i
      simp only [mem_iUnion, exists_prop]
      exact ⟨i, Finset.mem_erase.2 ⟨hii, Finset.mem_univ i⟩, hi⟩
  have hvolI : volume I = ENNReal.ofReal L := by
    rw [hI, Real.volume_Ioo]
    have : x + L - x = L := by ring
    rw [this]
  have hsum : volume (E i₀) + volume V ≤ ENNReal.ofReal L := by
    calc volume (E i₀) + volume V
        ≤ volume (E i₀) + ∑ i ∈ Finset.univ.erase i₀, volume (E i) :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ = ∑ i, volume (E i) :=
          Finset.add_sum_erase Finset.univ (fun i => volume (E i)) (Finset.mem_univ i₀)
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal ℓ := Finset.sum_le_sum fun i _ => hEv i
      _ = ENNReal.ofReal L := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hlogR.le)]
          simp [hLdef]
  by_cases hne : (I ∩ V).Nonempty
  · -- two overlapping open sets: too much measure
    have hconn : (I ∩ (E i₀ ∩ V)).Nonempty :=
      isPreconnected_Ioo (E i₀) V (hEo i₀) hVo hsubI ⟨_, hmid, hi₀⟩ hne
    have hpos : 0 < volume (E i₀ ∩ V) :=
      ((hEo i₀).inter hVo).measure_pos volume (hconn.mono inter_subset_right)
    have hle : ENNReal.ofReal L + volume (E i₀ ∩ V) ≤ ENNReal.ofReal L := by
      calc ENNReal.ofReal L + volume (E i₀ ∩ V)
          ≤ volume (E i₀ ∪ V) + volume (E i₀ ∩ V) := by
            rw [← hvolI]
            exact add_le_add (measure_mono hsubI) le_rfl
        _ = volume (E i₀) + volume V := measure_union_add_inter _ hVo.measurableSet
        _ ≤ ENNReal.ofReal L := hsum
    exact absurd hle (not_le.2 (ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos.ne'))
  · -- one runner is bad on the whole window
    have hsub : I ⊆ E i₀ := by
      intro s hs
      rcases hsubI hs with h | h
      · exact h
      · exact absurd ⟨s, hs, h⟩ hne
    have h : ENNReal.ofReal L ≤ ENNReal.ofReal ℓ := by
      rw [← hvolI]
      exact (measure_mono hsub).trans (hEv i₀)
    have := (ENNReal.ofReal_le_ofReal_iff hlogR.le).1 h
    linarith

/-! ### Lower bound: the cascade -/

/-- **Cascade.** Needs only `δ R^(d-1) ≤ 1-δ`. For `T < δ R^d` some speeds in `[1,∞)^d`
have no lonely time in `[0,T]`. -/
theorem cascade {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hadm : δ * R δ ^ (d - 1) ≤ 1 - δ) {T : ℝ} (hT : T < δ * R δ ^ d) :
    ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧
      ∀ t, 0 ≤ t → t ≤ T → ¬ (Good δ t ∧ ∀ i, Good δ (t * z i)) := by
  have hR := one_lt_R h0 h1
  have hR0 : (0 : ℝ) < R δ := by linarith
  have hd1 : (0 : ℝ) < 1 - δ := by linarith
  have hM : (0 : ℝ) < δ * R δ ^ d := mul_pos h0 (pow_pos hR0 d)
  -- choice of q
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ T < δ * R δ ^ d * q ^ (d + 1) := by
    set r := max (T / (δ * R δ ^ d)) 0 with hr
    have hr0 : 0 ≤ r := le_max_right _ _
    have hr1 : r < 1 := max_lt ((div_lt_one hM).2 hT) one_pos
    have hn : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    set ε := (1 - r) / 2 / ((d : ℝ) + 1) with hε
    have hε0 : 0 < ε := by
      have : 0 < 1 - r := by linarith
      positivity
    have hε1 : ε ≤ 1 / 2 := (div_le_self (by linarith) hn1).trans (by linarith)
    have hnε : ((d : ℝ) + 1) * ε = (1 - r) / 2 := by
      rw [hε]
      exact mul_div_cancel₀ _ hn.ne'
    refine ⟨1 - ε, by linarith, by linarith, ?_⟩
    have hb := one_add_mul_le_pow (a := -ε) (by linarith) (d + 1)
    push_cast at hb
    have hb2 : r < (1 - ε) ^ (d + 1) := by
      have e : (1 : ℝ) + -ε = 1 - ε := by ring
      rw [e] at hb
      have e2 : ((d : ℝ) + 1) * -ε = -((1 - r) / 2) := by rw [mul_neg, hnε]
      rw [e2] at hb
      linarith
    have hb3 : T / (δ * R δ ^ d) < (1 - ε) ^ (d + 1) := (le_max_left _ _).trans_lt hb2
    have := (div_lt_iff₀ hM).1 hb3
    linarith [mul_comm ((1 - ε) ^ (d + 1)) (δ * R δ ^ d)]
  let s : ℕ → ℝ := fun j => δ * R δ ^ j * q ^ (j + 1)
  have hs0 : ∀ j, 0 < s j := fun j => mul_pos (mul_pos h0 (pow_pos hR0 j)) (pow_pos hq0 _)
  have hstep : ∀ j, s (j + 1) < s j * R δ := by
    intro j
    have e : s (j + 1) = s j * R δ * q := by
      show δ * R δ ^ (j + 1) * q ^ (j + 1 + 1) = δ * R δ ^ j * q ^ (j + 1) * R δ * q
      ring
    rw [e]
    exact mul_lt_of_lt_one_right (mul_pos (hs0 j) hR0) hq1
  -- the first n arcs and [0,δ) cover [0, s n]
  have hcov : ∀ n : ℕ, ∀ t, t ≤ s n → t < δ ∨ ∃ j, j < n ∧ s j < t ∧ t < s j * R δ := by
    intro n
    induction n with
    | zero =>
      intro t ht
      left
      have e : s 0 = δ * q := by
        show δ * R δ ^ 0 * q ^ (0 + 1) = δ * q
        ring
      rw [e] at ht
      exact ht.trans_lt (mul_lt_of_lt_one_right h0 hq1)
    | succ n ih =>
      intro t ht
      rcases le_or_gt t (s n) with h | h
      · rcases ih t h with h' | ⟨j, hj, hj'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨j, by omega, hj'⟩
      · exact Or.inr ⟨n, by omega, h, ht.trans_lt (hstep n)⟩
  refine ⟨fun i => (1 - δ) / s i, ?_, ?_⟩
  · intro i
    show 1 ≤ (1 - δ) / s i
    rw [le_div_iff₀ (hs0 i), one_mul]
    have a1 : s i ≤ δ * R δ ^ (i : ℕ) :=
      mul_le_of_le_one_right (mul_pos h0 (pow_pos hR0 _)).le (pow_le_one₀ hq0.le hq1.le)
    have a2 : R δ ^ (i : ℕ) ≤ R δ ^ (d - 1) :=
      pow_le_pow_right₀ hR.le (by have := i.isLt; omega)
    exact a1.trans ((mul_le_mul_of_nonneg_left a2 h0.le).trans hadm)
  · rintro t ht0 htT ⟨hg0, hg⟩
    have htd : t ≤ s d := htT.trans hq.le
    rcases hcov d t htd with h | ⟨j, hj, hj1, hj2⟩
    · refine not_good_of_abs 0 ?_ hg0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg ht0]
      exact h
    · refine not_good_of_abs 1 ?_ (hg ⟨j, hj⟩)
      show |t * ((1 - δ) / s j) - ((1 : ℤ) : ℝ)| < δ
      have hsj := hs0 j
      have e : t * ((1 - δ) / s j) = t / s j * (1 - δ) := by ring
      have b1 : 1 < t / s j := (one_lt_div hsj).2 hj1
      have b2 : t / s j < R δ := by
        rw [div_lt_iff₀ hsj, mul_comm]
        exact hj2
      have b3 : R δ * (1 - δ) = 1 + δ := by
        unfold R
        exact div_mul_cancel₀ _ hd1.ne'
      have b4 : t / s j * (1 - δ) < 1 + δ := by
        rw [← b3]
        exact mul_lt_mul_of_pos_right b2 hd1
      have b5 : 1 - δ < t / s j * (1 - δ) := lt_mul_of_one_lt_left hd1 b1
      rw [e, Int.cast_one, abs_lt]
      constructor <;> linarith

/-! ### The theorem -/

/-- **Theorem T.** On the range `R^d ≤ (2-δ)/(1-δ)` the worst first lonely time is `δ R^d`,
and it is not attained. -/
theorem theorem_T {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (hS : R δ ^ d ≤ (2 - δ) / (1 - δ)) :
    (∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) →
      ∃ t, 0 ≤ t ∧ t < δ * R δ ^ d ∧ Good δ t ∧ ∀ i, Good δ (t * z i)) ∧
    (∀ T, T < δ * R δ ^ d → ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧
      ∀ t, 0 ≤ t → t ≤ T → ¬ (Good δ t ∧ ∀ i, Good δ (t * z i))) := by
  refine ⟨fun z hz => ?_, fun T hT => ?_⟩
  · obtain ⟨t, h, h'⟩ := lonely_before hd h0 h1 hS z hz
    exact ⟨t, h0.le.trans h, h'⟩
  · refine cascade (by omega) h0 h1 ?_ hT
    have h5 := delta_le_fifth h0 h1 hd hS
    have a : R δ ^ (d - 1) ≤ R δ ^ d :=
      pow_le_pow_right₀ (one_lt_R h0 h1).le (by omega)
    exact (mul_le_mul_of_nonneg_left (a.trans hS) h0.le).trans (delta_mul_le h0 h5)

end LonelyTime

#print axioms LonelyTime.lonely_before
#print axioms LonelyTime.cascade
#print axioms LonelyTime.theorem_T
