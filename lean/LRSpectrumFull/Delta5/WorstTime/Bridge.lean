module
/-
  Delta5/WorstTime/Bridge: from Rifford's covering numbers `N_d` to upper bounds on the worst
  first lonely time `T_d(delta)`.

  STATUS: written 2026-12-26 by a Sonnet seat (LEAN_T6A); compiled 2026-12-26 as a single module (plain `lean`, exit 0, no errors, no warnings); the six theorems listed depend only on propext, Classical.choice, Quot.sound. BridgeFinal (N_6, N_7 closure) is NOT compiled.
  Intended destination: programme/lean-mathlib/LRSpectrumFull/Delta5/WorstTime/Bridge.lean
  (dependency-light part: core bridge, d = 5 unconditional from the released `RiffordN5.riffordN_five`,
  d = 6 and d = 7 as explicit hypotheses).  The unconditional d = 6, 7 corollaries are in the
  companion file WorstTimeBridgeFinal.lean.

  Conventions.  `worstTime d delta` (Delta5/WorstTime/Defs.lean) = sup over z in [1,oo)^d of the
  infimum of lonely times t >= 0, where `LonelyAt delta z t` means `Good delta t` and
  `Good delta (t * z i)` for all i (closed condition `delta <= |u - round u|`, common start,
  time measured in laps of the speed-1 runner).  Dictionary used in the corollaries:
  `dubatsS k := worstTime (k-1) (1/(k+1))`, i.e. k speeds in total, level 1/(k+1).

  Main statements.
  * `upperBound_of_riffordN_le`: `riffordN d <= N` gives `UpperBound d (delta d) (N - delta d)`.
  * `worstTime_le_of_riffordN`: `worstTime d (delta d) <= N - delta d`.
  * `worstTime_five_le`: `worstTime 5 (1/7) <= 13/7`   (from `RiffordN5.riffordN_five`).
  * `worstTime_six_le_of`: `riffordN 6 = 2 -> worstTime 6 (1/8) <= 15/8`.
  * `worstTime_seven_le_of`: `riffordN 7 <= N -> worstTime 7 (1/9) <= N - 1/9`.
-/
public import LRSpectrumFull.Delta5.WorstTime.Defs
public import LRSpectrumFull.CoveringAtInfinity

@[expose] public section

open CoveringAtInfinity (riffordN delta K KRounds Covered admissible le_nd_of_mem_K)

namespace Delta5.WorstTime.Bridge

/-- `delta d = 1/(d+2)` as a real number. -/
lemma delta_eq (d : ℕ) : delta d = 1 / ((d : ℝ) + 2) := rfl

lemma delta_pos (d : ℕ) : 0 < delta d := by
  rw [delta_eq]; positivity

/-- **Core bridge.**  If `N_d <= N` then every `z in [1,oo)^d` has a lonely time in
`[0, N - delta_d]` at level `delta_d = 1/(d+2)`.  (`Covered n delta z` gives `t` in the first `n`
rounds `KRounds n delta`, which lies in `[delta, n - delta]`, with `t` and every `t * z i` in `K delta`;
`le_nd_of_mem_K` turns membership in `K delta` into `Good delta`.) -/
theorem upperBound_of_riffordN_le {d N : ℕ} (h : riffordN d ≤ (N : ℕ∞)) :
    UpperBound d (delta d) ((N : ℝ) - delta d) := by
  have hlt : riffordN d < (((N + 1 : ℕ)) : ℕ∞) :=
    h.trans_lt (ENat.coe_lt_coe.2 (Nat.lt_succ_self _))
  unfold riffordN at hlt
  obtain ⟨_, ⟨n, ⟨_, h2⟩, rfl⟩, hn⟩ := sInf_lt_iff.1 hlt
  have hnN : n ≤ N := Nat.lt_succ_iff.1 (ENat.coe_lt_coe.1 hn)
  intro z hz
  obtain ⟨t, ⟨k, hk, hk1, hk2⟩, hi⟩ := h2 z hz
  have hδ := delta_pos d
  have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (by omega : k + 1 ≤ N)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨t, by linarith, by linarith, ?_, fun i => ?_⟩
  · exact le_nd_of_mem_K hδ ⟨k, hk1, hk2⟩
  · exact le_nd_of_mem_K hδ (hi i)

/-- A uniform bound on lonely times bounds every `firstLonely`, hence `worstTime`. -/
theorem worstTime_le_of_upperBound {d : ℕ} {δ c : ℝ} (h : UpperBound d δ c) :
    worstTime d δ ≤ c := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, h0, htc, hl⟩ := h z.1 z.2
  exact (firstLonely_le h0 hl).trans htc

theorem bddAbove_of_upperBound {d : ℕ} {δ c : ℝ} (h : UpperBound d δ c) :
    BddAbove (Set.range fun z : Speeds d => firstLonely δ z.1) := by
  refine ⟨c, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, h0, htc, hl⟩ := h z.1 z.2
  exact (firstLonely_le h0 hl).trans htc

/-- `T_d(delta_d) <= N - delta_d` whenever `N_d <= N`. -/
theorem worstTime_le_of_riffordN {d N : ℕ} (h : riffordN d ≤ (N : ℕ∞)) :
    worstTime d (delta d) ≤ (N : ℝ) - delta d :=
  worstTime_le_of_upperBound (upperBound_of_riffordN_le h)

/-- Finiteness: `N_d < oo` makes the set of first lonely times bounded above. -/
theorem bddAbove_of_riffordN_lt_top {d : ℕ} (h : riffordN d < ⊤) :
    ∃ c : ℝ, UpperBound d (delta d) c ∧
      BddAbove (Set.range fun z : Speeds d => firstLonely (delta d) z.1) := by
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 h.ne
  have hle : riffordN d ≤ (N : ℕ∞) := hN.symm.le
  exact ⟨_, upperBound_of_riffordN_le hle, bddAbove_of_upperBound (upperBound_of_riffordN_le hle)⟩

/-! ### Dubats' notation (dictionary only) -/

/-- `S_k`: worst first lonely time of `k` speeds at level `1/(k+1)`; equals `T_(k-1)(1/(k+1))`
in the normalisation with a speed-1 base runner. -/
noncomputable def dubatsS (k : ℕ) : ℝ := worstTime (k - 1) (1 / ((k : ℝ) + 1))

/-! ### d = 5: `S_6 = T_5(1/7) <= 13/7` -/

lemma delta_five : delta 5 = 1 / 7 := by rw [delta_eq]; norm_num
lemma delta_six : delta 6 = 1 / 8 := by rw [delta_eq]; norm_num
lemma delta_seven : delta 7 = 1 / 9 := by rw [delta_eq]; norm_num

/-! ### d = 6 and d = 7 under explicit hypotheses (unconditional versions: WorstTimeBridgeFinal) -/

/-- `T_6(1/8) <= 15/8` from `N_6 = 2`. -/
theorem worstTime_six_le_of (h6 : riffordN 6 = 2) : worstTime 6 (1 / 8) ≤ 15 / 8 := by
  have h := worstTime_le_of_riffordN (d := 6) (N := 2) (by rw [h6]; simp)
  rw [delta_six] at h
  have e : ((2 : ℕ) : ℝ) - 1 / 8 = 15 / 8 := by norm_num
  rw [e] at h
  exact h

theorem dubatsS_seven_le_of (h6 : riffordN 6 = 2) : dubatsS 7 ≤ 15 / 8 := by
  have h := worstTime_six_le_of h6
  have e1 : (7 : ℕ) - 1 = 6 := rfl
  have e2 : (1 : ℝ) / (((7 : ℕ) : ℝ) + 1) = 1 / 8 := by norm_num
  unfold dubatsS
  rw [e1, e2]
  exact h

/-- `T_7(1/9) <= N - 1/9` from `N_7 <= N`. -/
theorem worstTime_seven_le_of {N : ℕ} (h7 : riffordN 7 ≤ (N : ℕ∞)) :
    worstTime 7 (1 / 9) ≤ (N : ℝ) - 1 / 9 := by
  have h := worstTime_le_of_riffordN (d := 7) (N := N) h7
  rw [delta_seven] at h
  exact h

end Delta5.WorstTime.Bridge

#print axioms Delta5.WorstTime.Bridge.upperBound_of_riffordN_le
#print axioms Delta5.WorstTime.Bridge.worstTime_six_le_of
#print axioms Delta5.WorstTime.Bridge.dubatsS_seven_le_of
#print axioms Delta5.WorstTime.Bridge.worstTime_seven_le_of

end
