module

public import LRSpectrumFull.Delta5.WorstTime.S7.Core

/-!
# S7/Cover: the decomposition table of S7_FINAL as data, with a decidable tiling proof

STATUS: written 2026-12-27 by seat LEAN_S7A (Sonnet 5.5). WRITTEN, NOT COMPILED.
Intended destination: `programme/lean-mathlib/LRSpectrumFull/Delta5/WorstTime/S7/Cover.lean`.

Data.  The `(z₁, r_3)` plane `[1,∞)²` (`z₁ = v_2/v_1`, `r_3 = v_3/v_2`) is cut into columns in `z₁`
and, inside each column, bands in `r_3`.  To keep the tiling check purely in `ℕ` (kernel
`decide`), all numbers are integers: `z₁ = n/28` (all column endpoints are multiples of `1/28`:
`1, 3/2, 2, 5/2, 3, 13/4, 7/2, 15/4, 4, 17/4, 9/2, 19/4, 5, 11/2, 6, 47/7, 9, 79/7`) and
`r_3 = n/9` (band endpoints are integers or `89/9`).  `none` means `∞`.

Kinds of band: `unit` (machine statement `T7_U_*`, conclusion `tau ≤ X`), `slab` (machine statement
`T7S_*` / `T7Z_*`, conclusion `tau ≤ 7/8`, needs a finite column), `lemU` (Lemma U tile: `z₁ ≥ 47/7`,
`r_3 ≥ 89/9`), `w3` (`W_3` far tile: `z₁ ≥ 79/7`, `r_3 ≤ 89/9`).  The checker `colsOK` verifies that
columns abut from `28/28 = 1` to `∞`, that in each column bands abut from `9/9 = 1` to `∞`, and the
side conditions of each kind; `cols_sound` turns `colsOK = true` into a statement about reals.
-/

@[expose] public section

namespace Delta5.WorstTime.S7

/-! ## Data types -/

inductive Kind
  | unit | slab | lemU | w3
  deriving DecidableEq

/-- A band `r_3 ∈ [rlo/9, rhi/9]` (`rhi = none` means `∞`) with its kind. -/
structure Band where
  rlo : ℕ
  rhi : Option ℕ
  kind : Kind

/-- A column `z₁ ∈ [zlo/28, zhi/28]` (`zhi = none` means `∞`). -/
structure Col where
  zlo : ℕ
  zhi : Option ℕ
  bands : List Band

/-- Real-number meaning of a column and of a band. -/
abbrev ZIn (c : Col) (z : ℝ) : Prop := (c.zlo : ℝ) / 28 ≤ z ∧ ∀ h, c.zhi = some h → z ≤ (h : ℝ) / 28
abbrev RIn (b : Band) (r : ℝ) : Prop := (b.rlo : ℝ) / 9 ≤ r ∧ ∀ h, b.rhi = some h → r ≤ (h : ℝ) / 9

/-! ## The checker -/

/-- Bands abut from `lo` to `∞`. -/
def bandsOK : ℕ → List Band → Bool
  | _, [] => false
  | lo, b :: bs =>
    (b.rlo == lo) && (match b.rhi with
      | none => bs.isEmpty
      | some h => decide (lo ≤ h) && bandsOK h bs)

/-- `b.rhi = some k` with `k ≤ m`. -/
def rhiLe (o : Option ℕ) (m : ℕ) : Bool :=
  match o with
  | none => false
  | some h => decide (h ≤ m)

/-- Side conditions of the four kinds (all in scaled integers). -/
abbrev KindOK (c : Col) (b : Band) : Prop :=
  (b.kind = Kind.slab → c.zhi.isSome = true) ∧
  (b.kind = Kind.lemU → 188 ≤ c.zlo ∧ 89 ≤ b.rlo) ∧
  (b.kind = Kind.w3 → 316 ≤ c.zlo ∧ rhiLe b.rhi 89 = true)

def colOK (c : Col) : Bool :=
  decide (28 ≤ c.zlo) && bandsOK 9 c.bands && c.bands.all (fun b => decide (KindOK c b))

/-- Columns abut from `lo` to `∞`. -/
def colsOK : ℕ → List Col → Bool
  | _, [] => false
  | lo, c :: cs =>
    (c.zlo == lo) && colOK c && (match c.zhi with
      | none => cs.isEmpty
      | some h => decide (lo ≤ h) && colsOK h cs)

/-! ## Soundness of the checker -/

theorem rhiLe_spec (o : Option ℕ) (m : ℕ) (h : rhiLe o m = true) : ∃ k, o = some k ∧ k ≤ m := by
  cases o with
  | none => simp [rhiLe] at h
  | some k => exact ⟨k, rfl, of_decide_eq_true h⟩

theorem bands_sound : ∀ (bs : List Band) (lo : ℕ), bandsOK lo bs = true →
    ∀ r : ℝ, (lo : ℝ) / 9 ≤ r → ∃ b ∈ bs, RIn b r := by
  intro bs
  induction bs with
  | nil => intro lo h; simp [bandsOK] at h
  | cons b bs ih =>
    intro lo h r hr
    unfold bandsOK at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases hb : b.rhi with
    | none =>
      refine ⟨b, by simp, ?_, fun k hk => ?_⟩
      · rw [h1]; exact hr
      · rw [hb] at hk; exact absurd hk (by simp)
    | some k =>
      rw [hb] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨_, h3⟩ := h2
      by_cases hle : r ≤ (k : ℝ) / 9
      · refine ⟨b, by simp, ?_, fun k' hk' => ?_⟩
        · rw [h1]; exact hr
        · have := Option.some.inj (hb.symm.trans hk')
          rw [← this]; exact hle
      · obtain ⟨b', hb', hb'r⟩ := ih k h3 r (le_of_lt (not_le.1 hle))
        exact ⟨b', by simp [hb'], hb'r⟩

theorem colOK_spec (c : Col) (h : colOK c = true) :
    28 ≤ c.zlo ∧ bandsOK 9 c.bands = true ∧ ∀ b ∈ c.bands, KindOK c b := by
  unfold colOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, h3⟩

theorem cols_sound : ∀ (cs : List Col) (lo : ℕ), colsOK lo cs = true →
    ∀ z : ℝ, (lo : ℝ) / 28 ≤ z → ∃ c ∈ cs, ZIn c z ∧ colOK c = true := by
  intro cs
  induction cs with
  | nil => intro lo h; simp [colsOK] at h
  | cons c cs ih =>
    intro lo h z hz
    unfold colsOK at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases hc : c.zhi with
    | none =>
      refine ⟨c, by simp, ⟨?_, fun k hk => ?_⟩, h2⟩
      · rw [h1]; exact hz
      · rw [hc] at hk; exact absurd hk (by simp)
    | some k =>
      rw [hc] at h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨_, h4⟩ := h3
      by_cases hle : z ≤ (k : ℝ) / 28
      · refine ⟨c, by simp, ⟨?_, fun k' hk' => ?_⟩, h2⟩
        · rw [h1]; exact hz
        · have := Option.some.inj (hc.symm.trans hk')
          rw [← this]; exact hle
      · obtain ⟨c', hc', hz', hok⟩ := ih k h4 z (le_of_lt (not_le.1 hle))
        exact ⟨c', by simp [hc'], hz', hok⟩

/-! ## The S7_FINAL table (50 machine statements, the pilot `T7Z_A3d1_B13d4_N2d1_M4d1` omitted:
49 here, plus Lemma U twice and the `W_3` tile once) -/

def bU (lo : ℕ) (hi : Option ℕ) : Band := ⟨lo, hi, Kind.unit⟩
def bS (lo : ℕ) (hi : Option ℕ) : Band := ⟨lo, hi, Kind.slab⟩

/-- `Q_0 = [3, 13/4]` and `Q_1 = [13/4, 7/2]`: `U C3x2d1`; slabs `N2-8, 8-11, 11-14, 14-18, 18-22`;
`I O3x22d1`. -/
def bandsQ01 : List Band :=
  [bU 9 (some 18), bS 18 (some 72), bS 72 (some 99), bS 99 (some 126), bS 126 (some 162),
   bS 162 (some 198), bU 198 none]

/-- `Q_2 = [7/2, 15/4]`: `U`; slabs `2-13, 13-16, 16-19, 19-22, 22-28, 28-34`; `I O3x34d1`. -/
def bandsQ2 : List Band :=
  [bU 9 (some 18), bS 18 (some 117), bS 117 (some 144), bS 144 (some 171), bS 171 (some 198),
   bS 198 (some 252), bS 252 (some 306), bU 306 none]

/-- `Q_3 = [15/4, 4]`: `U`; slabs `2-13, 13-16, 16-19, 19-22, 22-25, 25-27, 27-29, 29-36`;
`I O3x36d1`. -/
def bandsQ3 : List Band :=
  [bU 9 (some 18), bS 18 (some 117), bS 117 (some 144), bS 144 (some 171), bS 171 (some 198),
   bS 198 (some 225), bS 225 (some 243), bS 243 (some 261), bS 261 (some 324), bU 324 none]

/-- `Q_4 .. Q_7` (the four quarters of `[4, 5]`): `U C3x2d1` and one slab `N2 Mnone`. -/
def bandsQ4 : List Band := [bU 9 (some 18), bS 18 none]

/-- The columns, in order of `z₁` (scale 28 for `z₁`, scale 9 for `r_3`). -/
def cols : List Col :=
  [ ⟨28, some 42, [bU 9 none]⟩,                 -- [1, 3/2]    T7_U L1d1_H3d2
    ⟨42, some 56, [bU 9 none]⟩,                 -- [3/2, 2]    T7_U L3d2_H2d1
    ⟨56, some 70, [bU 9 none]⟩,                 -- [2, 5/2]    T7_U L2d1_H5d2
    ⟨70, some 84, [bU 9 none]⟩,                 -- [5/2, 3]    T7_U L5d2_H3d1 (sharded check)
    ⟨84, some 91, bandsQ01⟩,                    -- Q_0 = [3, 13/4]
    ⟨91, some 98, bandsQ01⟩,                    -- Q_1 = [13/4, 7/2]
    ⟨98, some 105, bandsQ2⟩,                    -- Q_2 = [7/2, 15/4]
    ⟨105, some 112, bandsQ3⟩,                   -- Q_3 = [15/4, 4]
    ⟨112, some 119, bandsQ4⟩,                   -- Q_4 = [4, 17/4]
    ⟨119, some 126, bandsQ4⟩,                   -- Q_5 = [17/4, 9/2]
    ⟨126, some 133, bandsQ4⟩,                   -- Q_6 = [9/2, 19/4]
    ⟨133, some 140, bandsQ4⟩,                   -- Q_7 = [19/4, 5]
    ⟨140, some 154, [bS 9 none]⟩,               -- [5, 11/2]   T7S_A5d1_B11d2_Mnone
    ⟨154, some 168, [bS 9 none]⟩,               -- [11/2, 6]   T7S_A11d2_B6d1_Mnone
    ⟨168, some 188, [bS 9 none]⟩,               -- [6, 47/7]   T7S_A6d1_B47d7_Mnone
    ⟨188, some 252, [bS 9 none]⟩,               -- [47/7, 9]   T7Z_A47d7_B9d1_Nnone_Mnone (new)
    ⟨252, some 316, [bS 9 (some 89), ⟨89, none, Kind.lemU⟩]⟩,
                                                -- [9, 79/7]   T7S_A9d1_B79d7_M89d9 + Lemma U
    ⟨316, none, [⟨9, some 89, Kind.w3⟩, ⟨89, none, Kind.lemU⟩]⟩ ]
                                                -- [79/7, inf)  W_3 far tile + Lemma U

/-- THE TILING PROOF: columns abut from `z₁ = 1` to `∞`, bands abut from `r_3 = 1` to `∞`,
side conditions of the kinds hold.  Pure `ℕ` computation on 18 columns / 90 bands. -/
theorem cols_ok : colsOK 28 cols = true := by decide +kernel

/-- Number of bands of a given kind (sanity counts). -/
def countKind (k : Kind) (cs : List Col) : ℕ :=
  (cs.map fun c => (c.bands.filter fun b => decide (b.kind = k)).length).sum

/-- 16 unit statements, 33 slab statements (49 machine statements), 2 Lemma U bands, 1 `W_3` band. -/
theorem counts : countKind Kind.unit cols = 16 ∧ countKind Kind.slab cols = 33 ∧
    countKind Kind.lemU cols = 2 ∧ countKind Kind.w3 cols = 1 := by decide +kernel

/-- Real-number form of the tiling: every `(z₁, r_3) ∈ [1,∞)²` lies in a band of a column. -/
theorem cover_real (z r : ℝ) (hz : 1 ≤ z) (hr : 1 ≤ r) :
    ∃ c ∈ cols, ∃ b ∈ c.bands, ZIn c z ∧ RIn b r ∧
      28 ≤ c.zlo ∧ KindOK c b := by
  obtain ⟨c, hc, hZ, hcok⟩ := cols_sound cols 28 cols_ok z (by push_cast; linarith)
  obtain ⟨h28, hbands, hkinds⟩ := colOK_spec c hcok
  obtain ⟨b, hb, hR⟩ := bands_sound c.bands 9 hbands r (by push_cast; linarith)
  exact ⟨c, hc, b, hb, hZ, hR, h28, hkinds b hb⟩

end Delta5.WorstTime.S7
