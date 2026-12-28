module

public import LRSpectrumFull.Delta5.WorstTime.S7.Core

/-!
# S7/Tiles: Lemma U and the `W_3` tile with the ROUND-0 conclusion (`tau ≤ 7/8`), level `1/8`

STATUS: written 2026-12-27 by seat LEAN_S7A (Sonnet 5.5). WRITTEN, NOT COMPILED.
Intended destination: `programme/lean-mathlib/LRSpectrumFull/Delta5/WorstTime/S7/Tiles.lean`.

The released `RiffordN6.lemma_U`, `RiffordN6.lemma_W'`, `RiffordN6.unitGood_sorted` conclude `UnitGood`
(`∃ k < 2`, time up to `15/8`).  The round `k = 0` is only inside the proof terms (`refine ⟨0, ...⟩`
in `lemma_U`, `round0` in the `W_3` callbacks).  Here the same proofs are restated with the
conclusion `Round0 z` (a time in `[1/8, 7/8]`, all six runners `1/8`-good); the proof bodies are
copied from `Delta5/Six/Lemmas.lean` (`lemma_U1`) and `RiffordN6/Main.lean`, with the single change
that the round is `0`.

Hypotheses (explicit arguments, no axioms): `hL : St 4 L23` (list `L2.3`), `hP1 : P1_stmt`
(`St(6; W_3)`), exactly the search statements of the released `N_6` development.
-/

@[expose] public section

open CoveringAtInfinity Set

namespace Delta5.WorstTime.S7

open RiffordN5 (nd_add_int le_nd_of_Icc)
open RiffordN6 (Entry St L23 L23_spec PhaseStmt W3 P1_stmt W3_p1 W3_pge2 gapLo gapHi
  lemma_ICW_interval exists_n)

/-! ## Lemma U, round 0 -/

/-- **Lemma U, round-0 form.**  `z₁ ≥ 47/7` and `z₂ ≥ (89/9) z₁` give a time `s ∈ [1/8, 7/8]` at which
all six runners are `1/8`-good (proof of `RiffordN6.lemma_U` with the round-0 conclusion kept). -/
theorem lemma_U_round0 (hL : St 4 L23) (z : Fin 6 → ℝ) (hz : Monotone z) (h0 : 47/7 ≤ z 0)
    (h1 : 89/9 * z 0 ≤ z 1) : Round0 z := by
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_n (z 0) h0
  set a := z 0 with ha_def
  set b := z 1 with hb_def
  have ha : 0 < a := by linarith
  have hb : 0 < b := by nlinarith
  set r := a / b with hr_def
  have hr0 : 0 < r := div_pos ha hb
  have hr : r ≤ 9/89 := by rw [hr_def, div_le_iff₀ hb]; linarith
  set t0 := ((n:ℝ) + (1 - r) / 16) / a with ht0
  have hle : ∀ i : Fin 4, b ≤ z ⟨i.1 + 2, by omega⟩ :=
    fun i => hz (show (⟨1, by norm_num⟩ : Fin 6) ≤ ⟨i.1 + 2, by omega⟩ from Fin.mk_le_mk.2 (by omega))
  obtain ⟨e, he, s, hA, hB, hc, hF, hT⟩ := lemma_ICW_interval (ι := Unit) L23 hL b 0
    (fun i => z ⟨i.1 + 2, by omega⟩) (fun _ => 0) hb hle (fun _ => a) (fun _ => 0)
    (fun _ => ha) (fun _ => 1/8) (fun _ => 7/8) (fun e _ => (e.1:ℤ) * n) t0 (by
      intro t ht e he
      obtain ⟨j2, j5, e0⟩ := L23_spec e he
      have j2' : (2:ℝ) ≤ e.1 := by exact_mod_cast j2
      have j5' : (e.1:ℝ) ≤ 5 := by exact_mod_cast j5
      have e0' : (e.2:ℝ) = 0 := by exact_mod_cast e0
      have hu1 : (n:ℝ) + (1 - r) / 16 ≤ t * a := by
        have := mul_le_mul_of_nonneg_right ht.1 ha.le
        rwa [ht0, div_mul_cancel₀ _ ha.ne'] at this
      have hu2 : t * a ≤ (n:ℝ) + (1 - r) / 16 + r := by
        have := mul_le_mul_of_nonneg_right ht.2 ha.le
        rwa [ht0, add_mul, div_mul_cancel₀ _ ha.ne', one_div_mul_eq_div] at this
      have E1 : ((e.1:ℝ) * t + ((e.2:ℝ) + 1/8) / b) * a = e.1 * (t * a) + r / 8 := by
        rw [e0', hr_def]; field_simp; ring
      have E2 : ((e.1:ℝ) * t + ((e.2:ℝ) + 7/8) / b) * a = e.1 * (t * a) + 7 * r / 8 := by
        rw [e0', hr_def]; field_simp; ring
      have p1 := mul_le_mul_of_nonneg_left hu1 (by linarith : (0:ℝ) ≤ e.1)
      have p2 := mul_le_mul_of_nonneg_left hu2 (by linarith : (0:ℝ) ≤ e.1)
      have q1 : 0 ≤ ((e.1:ℝ) - 2) * (1 - r) := mul_nonneg (by linarith) (by linarith)
      have q2 : 0 ≤ (5 - (e.1:ℝ)) * ((1 - r) / 16 + r) := mul_nonneg (by linarith) (by linarith)
      have q3 : 0 ≤ ((e.1:ℝ) - 2) * n := mul_nonneg (by linarith) (by positivity)
      have q4 : 0 ≤ (5 - (e.1:ℝ)) * n := mul_nonneg (by linarith) (by positivity)
      have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
      -- the two key inequalities, multiplied by `a`
      have K1 : (e.1:ℝ) * n + 1/8 ≤ ((e.1:ℝ) * t + ((e.2:ℝ) + 1/8) / b) * a := by
        rw [E1]; nlinarith
      have K2 : ((e.1:ℝ) * t + ((e.2:ℝ) + 7/8) / b) * a ≤ (e.1:ℝ) * n + 7/8 := by
        rw [E2]; nlinarith
      have G1 : gapLo e.1 ((e.1:ℤ) * n) a 0 ≤ e.1 * t + ((e.2:ℝ) + 1/8) / b := by
        unfold gapLo; rw [div_le_iff₀ ha]; push_cast; linarith
      have G2 : e.1 * t + ((e.2:ℝ) + 7/8) / b ≤ gapHi e.1 ((e.1:ℤ) * n) a 0 := by
        unfold gapHi; rw [le_div_iff₀ ha]; push_cast; linarith
      refine ⟨?_, ?_, fun _ => ⟨G1, G2⟩⟩
      · rw [← div_le_iff₀ ha] at K1
        refine le_trans ?_ K1
        rw [le_div_iff₀ ha]; nlinarith
      · rw [← le_div_iff₀ ha] at K2
        refine le_trans K2 ?_
        rw [div_le_iff₀ ha]; nlinarith)
  refine ⟨s, by simpa using hA, by simpa using hB, fun i => ?_⟩
  match i with
  | ⟨0, _⟩ => simpa using hT ()
  | ⟨1, _⟩ => simpa using hc
  | ⟨k + 2, hk⟩ => simpa using hF ⟨k, by omega⟩

/-! ## Lemma W′, round 0 -/

/-- **Lemma W′, round-0 form** (integer origin `p`): if every window `r = j p + κ` of `W` satisfies
`(1/8) z₁ ≤ r + 1/8` and `r + 7/8 ≤ (7/8) z₁` (round `0`), then `Round0 z`.
Copy of `RiffordN6.lemma_W'` with `k = 0`. -/
theorem lemma_W'_round0 (W : List Entry) (hW : PhaseStmt W) (z : Fin 6 → ℝ) (hz : Monotone z)
    (h1 : 1 ≤ z 0) (hw : z 1 ≤ 89/9 * z 0) (p : ℕ)
    (hround : ∀ e ∈ W,
      (1/8 : ℝ) * z 0 ≤ ((((e.1:ℤ) * p + e.2 : ℤ) : ℝ) + 1/8) ∧
      ((((e.1:ℤ) * p + e.2 : ℤ) : ℝ) + 7/8) ≤ (7/8 : ℝ) * z 0) :
    Round0 z := by
  have h0 : 0 < z 0 := by linarith
  set ω : Fin 5 → ℝ := fun i => z i.succ / z 0 with hω
  have hωm : Monotone ω := fun i j hij => div_le_div_of_nonneg_right (hz (Fin.succ_le_succ_iff.2 hij)) h0.le
  have hω1 : 1 ≤ ω 0 := (one_le_div h0).2 (hz (Fin.zero_le _))
  have hω2 : ω 0 ≤ 89/9 := by
    show z 1 / z 0 ≤ 89/9
    rw [div_le_iff₀ h0]; linarith
  obtain ⟨e, he, τ, hτ1, hτ2, hg⟩ := hW ω hωm hω1 hω2 (fun i => Int.fract ((p:ℝ) * ω i))
    (fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  obtain ⟨hr1, hr2⟩ := hround e he
  set r : ℝ := (((e.1:ℤ) * p + e.2 : ℤ) : ℝ) with hr
  have hrc : r = (e.1:ℝ) * p + e.2 := by rw [hr]; push_cast; ring
  set s := (r + (τ - e.2)) / z 0 with hs
  refine ⟨s, ?_, ?_, fun i => ?_⟩
  · rw [hs, le_div_iff₀ h0]; linarith
  · rw [hs, div_le_iff₀ h0]; linarith
  · refine Fin.cases ?_ (fun i => ?_) i
    · have e1 : s * z 0 = τ + (((e.1:ℤ) * p : ℤ) : ℝ) := by
        rw [hs, div_mul_cancel₀ _ h0.ne', hrc]; push_cast; ring
      rw [e1, nd_add_int]
      exact le_nd_of_Icc e.2 hτ1 (by linarith) (by norm_num)
    · have e1 : s * z i.succ = ((e.1:ℝ) * Int.fract ((p:ℝ) * ω i) + τ * ω i)
          + (((e.1:ℤ) * ⌊(p:ℝ) * ω i⌋ : ℤ) : ℝ) := by
        rw [hs, hrc, Int.fract, hω]; push_cast; field_simp; ring
      rw [e1, nd_add_int]
      exact hg i

/-- Round-0 coverage arithmetic: windows `r ∈ [rlo, rhi]` fit round `0` when `z₁ ≤ 8 rlo + 1`
and `8 rhi + 7 ≤ 7 z₁`. -/
lemma round0' {z0 : ℝ} {r rlo rhi : ℤ} (h1 : rlo ≤ r) (h2 : r ≤ rhi)
    (hlo : z0 ≤ 8 * (rlo:ℝ) + 1) (hhi : 8 * (rhi:ℝ) + 7 ≤ 7 * z0) :
    (1/8 : ℝ) * z0 ≤ (r:ℝ) + 1/8 ∧ (r:ℝ) + 7/8 ≤ (7/8 : ℝ) * z0 := by
  have a1 : (rlo:ℝ) ≤ r := by exact_mod_cast h1
  have a2 : (r:ℝ) ≤ rhi := by exact_mod_cast h2
  constructor <;> linarith

/-! ## The `W_3` tiles -/

/-- `W_3`, origin `p = 1`: `z₁ ∈ [47/7, 9]`, `z₂ ≤ (89/9) z₁` gives round 0 (not used by the S7
cover, where `(47/7, 9]` is closed by a machine slab; kept as the alternative route). -/
theorem tile_W3_p1 (hP1 : P1_stmt) (z : Fin 6 → ℝ) (hz : Monotone z) (h1 : 1 ≤ z 0)
    (hw : z 1 ≤ 89/9 * z 0) (h47 : 47/7 ≤ z 0) (h9 : z 0 ≤ 9) : Round0 z := by
  refine lemma_W'_round0 W3 hP1 z hz h1 hw 1 (fun e he => ?_)
  obtain ⟨a1, a2⟩ := W3_p1 e he
  exact round0' (z0 := z 0) (rlo := 1) (rhi := 5) (by exact_mod_cast a1) (by exact_mod_cast a2)
    (by push_cast; linarith) (by push_cast; linarith)

/-- **The `W_3` tile, round 0**: `z₁ ≥ 79/7`, `z₂ ≤ (89/9) z₁` (the tiles `p ≥ 2`, windows
`r ∈ [p, 5p-1]`, `z₁ ∈ [(40p-1)/7, 8p+1]`, which cover `[79/7, ∞)`) give a time `s ∈ [1/8, 7/8]`.
This is the branch `key` of `RiffordN6.unitGood_sorted` with round `0` kept. -/
theorem tile_W3_far (hP1 : P1_stmt) (z : Fin 6 → ℝ) (hz : Monotone z) (h79 : 79/7 ≤ z 0)
    (hw : z 1 ≤ 89/9 * z 0) : Round0 z := by
  have h0 : 1 ≤ z 0 := by linarith
  have key : ∀ p : ℕ, 2 ≤ p → z 0 ≤ 8 * (p:ℝ) + 1 → 40 * (p:ℝ) - 1 ≤ 7 * z 0 → Round0 z := by
    intro p hp hlo hhi
    refine lemma_W'_round0 W3 hP1 z hz h0 hw p (fun e he => ?_)
    obtain ⟨a1, a2⟩ := W3_pge2 p hp e he
    exact round0' (rlo := p) (rhi := 5 * p - 1) a1 a2 (by push_cast; linarith)
      (by push_cast; linarith)
  by_cases h17 : z 0 ≤ 17
  · exact key 2 le_rfl (by norm_num; linarith) (by norm_num; linarith)
  have h17' : 17 < z 0 := not_le.1 h17
  have c1 := Nat.le_ceil ((z 0 - 1) / 8)
  have c2 := Nat.ceil_lt_add_one (show 0 ≤ (z 0 - 1) / 8 by linarith)
  refine key ⌈(z 0 - 1) / 8⌉₊ ?_ (by linarith) (by linarith)
  have : (1:ℝ) < ⌈(z 0 - 1) / 8⌉₊ := by linarith
  exact_mod_cast this

/-! ## Tile predicates (used abstractly by the composition) -/

/-- Lemma U as a round-0 tile statement. -/
def LemUTile : Prop :=
  ∀ z : Fin 6 → ℝ, Monotone z → 47/7 ≤ z 0 → 89/9 * z 0 ≤ z 1 → Round0 z

/-- The far `W_3` tile as a round-0 tile statement. -/
def W3Tile : Prop :=
  ∀ z : Fin 6 → ℝ, Monotone z → 79/7 ≤ z 0 → z 1 ≤ 89/9 * z 0 → Round0 z

theorem lemUTile_of (hL : St 4 L23) : LemUTile := fun z hz h0 h1 => lemma_U_round0 hL z hz h0 h1

theorem w3Tile_of (hP1 : P1_stmt) : W3Tile := fun z hz h79 hw => tile_W3_far hP1 z hz h79 hw

end Delta5.WorstTime.S7
