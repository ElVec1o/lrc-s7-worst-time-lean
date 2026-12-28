module

public import LRSpectrumFull.Delta5.WorstTime.Basic

/-
  TLB/Step: one step of a bad-interval chain.  A runner of speed `v` with `v * w = zs` is bad
  (not `Good δ`) at every time `t` with `(m-δ)/zs * w < t < (m+δ)/zs * w`.
-/

@[expose] public section

open LonelyTime

namespace Delta5.WorstTime.TLB

theorem step {δ t v w zs : ℝ} (m : ℤ) (hw : 0 < w) (hv : v * w = zs) (hz : 0 < zs)
    (hg : Good δ (t * v)) (h1 : ((m : ℝ) - δ) / zs * w < t) (h2 : t < ((m : ℝ) + δ) / zs * w) :
    False := by
  have hvp : 0 < v := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hw.le]
  apply not_good_of_abs m _ hg
  have e1 : ((m : ℝ) - δ) / zs * w * v = (m : ℝ) - δ := by
    have : ((m : ℝ) - δ) / zs * w * v = ((m : ℝ) - δ) / zs * (v * w) := by ring
    rw [this, hv]; field_simp
  have e2 : ((m : ℝ) + δ) / zs * w * v = (m : ℝ) + δ := by
    have : ((m : ℝ) + δ) / zs * w * v = ((m : ℝ) + δ) / zs * (v * w) := by ring
    rw [this, hv]; field_simp
  have u1 := mul_lt_mul_of_pos_right h1 hvp
  have u2 := mul_lt_mul_of_pos_right h2 hvp
  rw [abs_lt]; constructor <;> linarith

end Delta5.WorstTime.TLB
