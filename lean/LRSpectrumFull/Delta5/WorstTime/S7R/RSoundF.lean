module

public import LRSpectrumFull.Delta5.WorstTime.S7R.RSoundE

/-!
# S7R soundness, part F (unit statements only): from a covered root cell to a good time

Scale-generalised, unit-mode-only version of `RiffordN6C.SoundF` (`baseRows` at scale `H = 8h`).
`good_of_cov_unit`: a covered cell whose rows are `baseRows S` or extra rows `ex` that hold at the
configuration `w` (speeds `w_i ≥ 1`, sorted) gives a window time `s` with `1/8 ≤ nd (s w_i)` for all `i`.
-/

@[expose] public section

namespace Delta5.WorstTime.S7R.Ck

open Finset CoveringAtInfinity Set

def sg (a : Nat) (c : Int) : Nat → Int := fun t => if t = a then c else 0

def mkRow (nv : Nat) (f : Nat → Int) : List Int := (List.range (nv + 1)).map f

/-- Root rows of a unit statement at scale `H`: box, sorted `ρ`. -/
def baseRows (S : Stmt) : List (List Int) :=
  ((List.range (S.L - 1)).flatMap (fun v =>
    [mkRow (S.L - 1) (sg (1 + v) (S.H : Int)),
     mkRow (S.L - 1) (fun t => sg 0 (S.H : Int) t + sg (1 + v) (-(S.H : Int)) t)])) ++
  ((List.range (S.n - 2)).map
    (fun i => mkRow (S.L - 1) (fun t => sg (1 + i) (S.H : Int) t + sg (2 + i) (-(S.H : Int)) t)))

lemma rep_congr {f : Pf} {v u : Nat → ℤ} (h : Rep f v) (e : ∀ t, v t = u t) : Rep f u :=
  fun hc => ⟨(h hc).1, fun t => ((h hc).2 t).trans (e t)⟩

lemma rep_packFrom : ∀ (l : List Int) (s : Nat),
    Rep (packFrom l s) (fun t => if s ≤ t then l.getD (t - s) 0 else 0) := by
  intro l
  induction l with
  | nil => intro s; exact rep_congr rep_zero (fun t => by simp)
  | cons a l ih =>
    intro s
    refine rep_congr (rep_add (rep_unit s a) (ih (s+1))) (fun t => ?_)
    rcases lt_trichotomy t s with h | rfl | h
    · simp [show ¬ t = s by omega, show ¬ s ≤ t by omega, show ¬ s + 1 ≤ t by omega]
    · simp
    · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), zero_add]
      obtain ⟨d, rfl⟩ : ∃ d, t = s + 1 + d := ⟨t - s - 1, by omega⟩
      rw [show s + 1 + d - s = d + 1 by omega, show s + 1 + d - (s + 1) = d by omega]
      simp

lemma ev_mkRow {L : Nat} (hL : 1 ≤ L) (f : Nat → Int) (x : Nat → ℝ)
    (hc : (packRow (mkRow (L - 1) f)).c < W) :
    ev L (cf (packRow (mkRow (L - 1) f))) x = ev L f x := by
  have E := (rep_packFrom (mkRow (L - 1) f) 0).cf_eq hc
  rw [show packRow (mkRow (L - 1) f) = packFrom (mkRow (L - 1) f) 0 from rfl, E]
  unfold ev
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have ht' : t < L := Finset.mem_range.1 ht
  simp [mkRow, List.getD_eq_getElem?_getD, show t < L - 1 + 1 by omega]

lemma ev_sg {L a : Nat} (c : Int) (x : Nat → ℝ) (h : a < L) : ev L (sg a c) x = c * x a :=
  ev_single L a c x h

lemma ev_sg2 {L a b : Nat} (c d : Int) (x : Nat → ℝ) (ha : a < L) (hb : b < L) :
    ev L (fun t => sg a c t + sg b d t) x = c * x a + d * x b := by
  rw [ev_add, ev_sg c x ha, ev_sg d x hb]


/-! ## The point of a configuration (unit mode) -/

noncomputable def ext {m : Nat} (w : Fin m → ℝ) (d : ℝ) (i : Nat) : ℝ := if h : i < m then w ⟨i, h⟩ else d

/-- `x₀ = 1`, `ρ_i = 1/w_{i-2}` at `i-1`. -/
noncomputable def pt (S : Stmt) (w : Fin (S.n - 1) → ℝ) (t : Nat) : ℝ :=
  if t = 0 then 1 else if t < S.n then 1 / ext w 1 (t - 1) else 0

section point
variable {S : Stmt} {w : Fin (S.n - 1) → ℝ}

lemma pt_rho (hn : 2 ≤ S.n) (i : Fin (S.n - 1)) : rho (pt S w) (i.1 + 2) = 1 / w i := by
  simp only [rho, pt, ext]
  rw [if_neg (by omega), if_pos (by omega), dif_pos (by omega)]
  congr 2

lemma ext_ge {m : Nat} {v : Fin m → ℝ} {d : ℝ} (hv : ∀ i, d ≤ v i) (i : Nat) : d ≤ ext v d i := by
  unfold ext; split_ifs <;> simp [hv]

lemma dom_pt (hu : S.unit = true) (hn : 2 ≤ S.n) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i) :
    Dom S (pt S w) := by
  have we := ext_ge (v := w) (d := 1) h1
  have hL : S.L = S.n := by rw [L_eq, hu]; simp
  refine ⟨hn, ⟨by simp [pt], fun t ht ht' => ?_⟩, fun i hi hi' => ?_, fun i hi hi' => ?_⟩
  · have hw1 := we (t - 1)
    simp only [pt]
    rw [if_neg (by omega), if_pos (by omega)]
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hw1⟩
  · have := pt_rho (w := w) hn ⟨i - 2, by omega⟩
    simp only [show i - 2 + 2 = i by omega] at this
    rw [this]; have := h1 ⟨i - 2, by omega⟩; positivity
  · have e1 := pt_rho (w := w) hn ⟨i - 2, by omega⟩
    have e2 := pt_rho (w := w) hn ⟨i - 1, by omega⟩
    simp only [show i - 2 + 2 = i by omega, show i - 1 + 2 = i + 1 by omega] at e1 e2
    rw [e1, e2]
    have m := hw (show (⟨i - 2, by omega⟩ : Fin (S.n - 1)) ≤ ⟨i - 1, by omega⟩ from Fin.mk_le_mk.2 (by omega))
    have := h1 ⟨i - 2, by omega⟩
    exact one_div_le_one_div_of_le (by linarith) m

lemma base_ok (hu : S.unit = true) (hn : 2 ≤ S.n) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i) :
    ∀ r ∈ baseRows S, RowSat S.L (pt S w) (packRow r) := by
  have hD := dom_pt hu hn hw h1
  have hL := L_ge hn
  have hL1 := L_pos hn
  have hHp := H_pos S
  intro r hr hc
  have hbox := hD.2.1
  simp only [baseRows, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ⟨v, hv, rfl | rfl⟩ | ⟨i, hi, rfl⟩
  · rw [ev_mkRow hL1 _ _ hc, ev_sg _ _ (by omega)]
    have := (hbox.2 (1 + v) (by omega) (by omega)).1
    push_cast; exact mul_nonneg hHp.le this
  · rw [ev_mkRow hL1 _ _ hc, ev_sg2 _ _ _ (by omega) (by omega), hbox.1]
    have := (hbox.2 (1 + v) (by omega) (by omega)).2
    push_cast; nlinarith
  · rw [ev_mkRow hL1 _ _ hc, ev_sg2 _ _ _ (by omega) (by omega)]
    have := hD.2.2.2 (i + 2) (by omega) (by omega)
    simp only [rho, show i + 2 - 1 = 1 + i by omega, show i + 2 + 1 - 1 = 2 + i by omega] at this
    push_cast; nlinarith

/-- **From a covered root cell to a good time (unit mode).** -/
theorem good_of_cov_unit (hu : S.unit = true) {c ex : List (List Int)} (hn : 2 ≤ S.n)
    (hc : ∀ r ∈ c, r ∈ baseRows S ++ ex) (hcov : Cov S c) (hw : Monotone w) (h1 : ∀ i, 1 ≤ w i)
    (hex : ∀ r ∈ ex, RowSat S.L (pt S w) (packRow r)) :
    ∃ win ∈ S.wins, ∃ s : ℝ, ((win.2.1 : ℤ) : ℝ) / (S.H : ℝ) ≤ s ∧ s ≤ ((win.2.2 : ℤ) : ℝ) / (S.H : ℝ) ∧
      ∀ i : Fin (S.n - 1), 1/8 ≤ nd (s * w i) := by
  have hD := dom_pt hu hn hw h1
  obtain ⟨win, hwin, s, hs1, hs2, hg⟩ := hcov _ hD (fun r hr => by
    simp only [packCell, List.mem_map] at hr
    obtain ⟨l, hl, rfl⟩ := hr
    refine ⟨wf_packRow l, ?_⟩
    rcases List.mem_append.1 (hc l hl) with h | h
    · exact base_ok hu hn hw h1 l h
    · exact hex l h)
  refine ⟨win, hwin, s, hs1, hs2, fun i => ?_⟩
  have := hg (i.1 + 2) (by omega) (by omega)
  rw [pt_rho hn] at this
  simp only [yv, hu, if_true, mul_zero, add_zero] at this
  have hwi := h1 i
  convert this using 2
  field_simp

end point

end Delta5.WorstTime.S7R.Ck
