module

public import LRSpectrumFull.Delta5.WorstTime.S7.Tiles
public import LRSpectrumFull.Delta5.WorstTime.S7.Slab
public import LRSpectrumFull.Delta5.WorstTime.S7.Cover
public import LRSpectrumFull.Delta5.WorstTime.Bridge

/-!
# S7/Compose: the final composition `T_6(1/8) = worstTime 6 (1/8) ≤ 26433/17672` (`S_7 ≤ X`)

STATUS: written 2026-12-27 by seat LEAN_S7A (Sonnet 5.5). WRITTEN, NOT COMPILED.
Intended destination: `programme/lean-mathlib/LRSpectrumFull/Delta5/WorstTime/S7/Compose.lean`.

Hypotheses (explicit arguments, never axioms):
* `hL : St 4 L23`, `hP1 : P1_stmt`  -- the released N_6 search statements (feed Lemma U and the W_3 tile);
* `HU : HUnit`  -- the 16 unit-frame machine statements (`T7_U_*`), replay obligations;
* `HS : HSlab`  -- the 33 slab machine statements (`T7S_*`, `T7Z_*`), replay obligations.
The cover (table of S7_FINAL) is proved by `Cover.cols_ok` (decidable, kernel).
-/

@[expose] public section

open CoveringAtInfinity Set

namespace Delta5.WorstTime.S7

open RiffordN6 (St L23 P1_stmt)

/-! ## Statements of the machine certificates, as predicates over the table -/

/-- A unit-frame statement for the box `column × band`: for every sorted `z` in the box, a time in
`[1/8,7/8] ∪ [9/8, X]` good for all six runners (`X = 26433/17672`). -/
def UnitStmtBox (c : Col) (b : Band) : Prop :=
  ∀ z : Fin 6 → ℝ, Monotone z → ZIn c (z 0) → RIn b (z 1 / z 0) → UnitWin z

/-- **`H_unit`**: every `unit` band of the table is a true unit-frame statement. -/
def HUnit : Prop :=
  ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.unit → UnitStmtBox c b

/-- **`H_slab`**: every `slab` band of the table (finite column `[A, B] = [zlo/28, h/28]`) is a true
slab statement for `r_3` in the band. -/
def HSlab : Prop :=
  ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.slab → ∀ h, c.zhi = some h →
    SlabStmt ((c.zlo : ℝ) / 28) ((h : ℝ) / 28) (RIn b)

/-! ## Composition on sorted vectors -/

/-- Every sorted `z ∈ [1,∞)⁶` has a time `s ≤ X` (given the tiles and the machine statements). -/
theorem sorted_timeBound (HU : HUnit) (HS : HSlab) (HT1 : LemUTile) (HT2 : W3Tile)
    (z : Fin 6 → ℝ) (hz : Monotone z) (h1 : ∀ i, 1 ≤ z i) : TimeBound z := by
  have hz0 : 0 < z 0 := lt_of_lt_of_le one_pos (h1 0)
  have hr1 : 1 ≤ z 1 / z 0 :=
    (one_le_div hz0).2 (hz (show (0 : Fin 6) ≤ 1 by decide))
  obtain ⟨c, hc, b, hb, hZ, hR, h28, hK⟩ := cover_real (z 0) (z 1 / z 0) (h1 0) hr1
  obtain ⟨hKs, hKu, hKw⟩ := hK
  cases hbk : b.kind with
  | unit =>
    exact unitWin_timeBound (HU c hc b hb hbk z hz hZ hR)
  | slab =>
    have hs : c.zhi.isSome = true := hKs hbk
    obtain ⟨h, hh⟩ : ∃ h, c.zhi = some h := by
      cases hzh : c.zhi with
      | none => rw [hzh] at hs; simp at hs
      | some h => exact ⟨h, rfl⟩
    have h28' : (28 : ℝ) ≤ c.zlo := by exact_mod_cast h28
    have hA : 0 < (c.zlo : ℝ) / 28 := div_pos (by linarith) (by norm_num)
    exact round0_timeBound
      (slab_round0 (HS c hc b hb hbk h hh) z hz hA hZ.1 (hZ.2 h hh) hR)
  | lemU =>
    obtain ⟨hz188, hr89⟩ := hKu hbk
    have a1 : (188 : ℝ) ≤ c.zlo := by exact_mod_cast hz188
    have a2 : (89 : ℝ) ≤ b.rlo := by exact_mod_cast hr89
    have h47 : 47 / 7 ≤ z 0 := by
      have := hZ.1
      linarith
    have hq : (89 : ℝ) / 9 ≤ (b.rlo : ℝ) / 9 := by linarith
    have hge : 89 / 9 * z 0 ≤ z 1 :=
      calc 89 / 9 * z 0 ≤ (b.rlo : ℝ) / 9 * z 0 := mul_le_mul_of_nonneg_right hq hz0.le
        _ ≤ z 1 := (le_div_iff₀ hz0).1 hR.1
    exact round0_timeBound (HT1 z hz h47 hge)
  | w3 =>
    obtain ⟨hz316, hrh⟩ := hKw hbk
    obtain ⟨k, hk, hk89⟩ := rhiLe_spec b.rhi 89 hrh
    have a1 : (316 : ℝ) ≤ c.zlo := by exact_mod_cast hz316
    have a2 : (k : ℝ) ≤ 89 := by exact_mod_cast hk89
    have h79 : 79 / 7 ≤ z 0 := by
      have := hZ.1
      linarith
    have hle : z 1 / z 0 ≤ (k : ℝ) / 9 := hR.2 k hk
    have hq : (k : ℝ) / 9 ≤ 89 / 9 := by linarith
    have hw : z 1 ≤ 89 / 9 * z 0 :=
      calc z 1 ≤ (k : ℝ) / 9 * z 0 := (div_le_iff₀ hz0).1 hle
        _ ≤ 89 / 9 * z 0 := mul_le_mul_of_nonneg_right hq hz0.le
    exact round0_timeBound (HT2 z hz h79 hw)

/-- `UpperBound 6 (1/8) X`: every `z ∈ [1,∞)⁶` has a lonely time in `[0, X]`. -/
theorem upperBound_six_X_of_tiles (HU : HUnit) (HS : HSlab) (HT1 : LemUTile) (HT2 : W3Tile) :
    UpperBound 6 (1/8) (26433/17672) := by
  intro z hz
  have hm : Monotone (z ∘ Tuple.sort z) := Tuple.monotone_sort z
  have hb := sorted_timeBound HU HS HT1 HT2 (z ∘ Tuple.sort z) hm (fun i => hz _)
  obtain ⟨t, h0, htc, hl⟩ := lonelyAt_of_timeBound hb
  exact ⟨t, h0, htc, lonelyAt_perm (Tuple.sort z) hl⟩

/-- With the released search statements for the tiles. -/
theorem upperBound_six_X (hL : St 4 L23) (hP1 : P1_stmt) (HU : HUnit) (HS : HSlab) :
    UpperBound 6 (1/8) (26433/17672) :=
  upperBound_six_X_of_tiles HU HS (lemUTile_of hL) (w3Tile_of hP1)

/-- **`S_7 ≤ X`** (Dubats' `S_7`, `X = 26433/17672`): `T_6(1/8) ≤ 26433/17672`, from the released
search statements `L2.3`, `P1` and the 49 machine statements (replay obligations `HUnit`, `HSlab`). -/
theorem worstTime_six_le_X (hL : St 4 L23) (hP1 : P1_stmt) (HU : HUnit) (HS : HSlab) :
    worstTime 6 (1/8) ≤ 26433/17672 :=
  Bridge.worstTime_le_of_upperBound (upperBound_six_X hL hP1 HU HS)

end Delta5.WorstTime.S7

#print axioms Delta5.WorstTime.S7.cols_ok
#print axioms Delta5.WorstTime.S7.worstTime_six_le_X
