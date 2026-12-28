# Technical note: Lean replay of the 49 machine statements behind `S_7 = 26433/17672`

Author: Vico Bonfioli (ElVec1o). Text and Lean produced by Anthropic Claude models under the author's direction. Not peer reviewed. Date: 2026-12-29.

## 1. Statement

For `d` speeds `z_1,...,z_d >= 1` (base runner of speed 1), a time `t >= 0` is lonely at level `delta` if `delta <= |t z - round(t z)|` for the base runner and every `z_i` (closed condition). `firstLonely` is the infimum of lonely times, `worstTime d delta` the supremum of `firstLonely` over all speed vectors (`lean/LRSpectrumFull/Delta5/WorstTime/Defs.lean`). The dictionary `Bridge.dubatsS k := worstTime (k-1) (1/(k+1))` (`Bridge.lean`) matches Dubats' `S_k` as a reading of the definitions: `S_7 = worstTime 6 (1/8)`.

Checked theorem (`S7R/RFinal2.lean`): `Delta5.WorstTime.S7R.dubatsS_seven_eq_X : Bridge.dubatsS 7 = 26433/17672`, standard axioms only, no hypotheses on the machine statements. `X = 26433/17672` (about 1.49576); the scale of the certificates is `8h = 17672`, i.e. `h = 2209`, so `1/8 = 2209/17672`, `7/8 = 15463/17672`, `9/8 = 19881/17672`, `X = 26433/17672`.

## 2. Proof architecture

The sorted speed vector `z = (v_2,...,v_7)/v_1` has `z_1 = v_2/v_1 >= 1` and `r_3 = v_3/v_2 >= 1`. The plane `[1,oo)^2` of `(z_1, r_3)` is cut into columns in `z_1` and bands in `r_3` by a table of integers (`S7/Cover.lean`, columns at multiples of `1/28`, bands at multiples of `1/9`; `cols_ok : colsOK 28 cols = true` by `decide +kernel`, `counts` shows 16 unit, 33 slab bands, and the tiles). Each band is one of

* `unit` (16): conclusion `tau <= X`, a time in `[1/8, 7/8] u [9/8, X]` good for all six `z_i` (`UnitWin`); machine statement `T7_U_*`, hypothesis `HUnit`;
* `slab` (33): conclusion `tau <= 7/8` after the round-0 reduction of the slab `z_1 in [A, B]` to the frame of the runner of speed `z_1` (slab lemma `S7/Slab.lean`); machine statements `T7S_*`, `T7Z_*`, hypothesis `HSlab`;
* tile Lemma U (`z_1 >= 47/7`, `r_3 >= 89/9`) and the far tile `W_3` (`z_1 >= 79/7`, `r_3 <= 89/9`) (`S7/Tiles.lean`), from the search statements `hL : St 4 L23` and `hP1 : P1_stmt`.

`S7/Compose.lean` composes these into `worstTime_six_le_X` (explicit hypotheses `hL`, `hP1`, `HUnit`, `HSlab`); `S7/Final.lean` adds the lower bound `Delta5.New.TLB.D6.lower : LowerBound 6 (1/8) (26433/17672)` and gives `dubatsS_seven_eq_X` under the same hypotheses. This repository discharges `HUnit`, `HSlab` by the replay (`S7R.Ck.hunit`, `S7R.Ck.hslab`, `RGlue`, `RFinal`: `dubatsS_seven_eq_X_of_lists`, under `hL`, `hP1` and the list statements `hT0`), and `hL`, `hP1`, `hT0` from the `N_6` replay closure (`RFinal2`: `lists_St`, `hL_of`, `hP1_of` from `RiffordN6.Ck.lists_ok`, `RiffordN6.Ck.P1_ok`).

## 3. Certificates and checker

* The certificates are in the stream format of the `N_6 = 2` development (not the `T6B` format of the `S_6` replay): per statement an archive `s7_<id>.tar.zst` with `hdr.txt` (id, mode, `n`, `scale`, windows), `seed.bin` and `pieces/*.bin`; sha256 of archives and of every member are pinned (`data/STREAMS_ARCHIVES.sha256`, `data/STREAMS.sha256`; 50 archives: 49 statements and the test statement `T7Z_A3d1_B13d4_N2d1_M4d1`).
* A certificate of "`g >= 0` on a cell of affine forms" is a proof tree (split by a form, leaf with a witness record, empty cell, or a hole referring to another cell), with facts checked in exact integer arithmetic on packed forms (`S7R/RCk.lean`, generalised from scale 8 to scale `8h` by a field `h` of `Stmt`; `h = 1` is the original `N_6` checker). Soundness is proved once for every token list (`RSoundA`-`RSoundE`; `RSoundF`: unit root cell to a good time). Each leaf is a `chkSlice ... = true` fact decided by `Eq.refl` in the kernel.
* The root-cell bridges `RRootU`, `RRootS` turn the root cell of a statement into `UnitStmtBox` / `SlabStmt` of `S7/Compose`, `S7/Slab`; numeric side conditions (parameters from the statement table) are re-derived by `decide`.
* Generator `gen/` (`n6gen`): per part, regenerates the Lean data bundle (module `S7R/E/<id>/P<g>.lean` with the tokens, and `G`, `S` modules) from the streams. Untrusted: a wrong bundle cannot make a false fact check.

## 4. The 49 statements

Columns: `z1 range` and `r3 range` are the intervals of `z_1` and `r_3` of the statement (from `scripts/ci/stmts.py`, scale 28 for `z_1`, scale 9 for `r_3`; `inf` = unbounded). Same table: `data/statements.tsv`. Totals: 16 unit and 33 slab statements, 6,302 parts, 20,114,769 leaves.

| # | kind | id | z1 range | r3 range | parts | leaves |
|---|---|---|---|---|---|---|
| 1 | unit | `T7_U_W26433d17672_L13d4_H7d2_C3x2d1` | [13/4, 7/2] | [1, 2] | 14 | 22,853 |
| 2 | unit | `T7_U_W26433d17672_L13d4_H7d2_O3x22d1` | [13/4, 7/2] | [22, inf] | 1 | 901 |
| 3 | unit | `T7_U_W26433d17672_L15d4_H4d1_C3x2d1` | [15/4, 4] | [1, 2] | 17 | 53,037 |
| 4 | unit | `T7_U_W26433d17672_L15d4_H4d1_O3x36d1` | [15/4, 4] | [36, inf] | 1 | 4 |
| 5 | unit | `T7_U_W26433d17672_L17d4_H9d2_C3x2d1` | [17/4, 9/2] | [1, 2] | 21 | 46,583 |
| 6 | unit | `T7_U_W26433d17672_L19d4_H5d1_C3x2d1` | [19/4, 5] | [1, 2] | 27 | 79,581 |
| 7 | unit | `T7_U_W26433d17672_L1d1_H3d2` | [1, 3/2] | [1, inf] | 7 | 21,208 |
| 8 | unit | `T7_U_W26433d17672_L2d1_H5d2` | [2, 5/2] | [1, inf] | 346 | 1,824,040 |
| 9 | unit | `T7_U_W26433d17672_L3d1_H13d4_C3x2d1` | [3, 13/4] | [1, 2] | 13 | 28,826 |
| 10 | unit | `T7_U_W26433d17672_L3d1_H13d4_O3x22d1` | [3, 13/4] | [22, inf] | 1 | 91 |
| 11 | unit | `T7_U_W26433d17672_L3d2_H2d1` | [3/2, 2] | [1, inf] | 52 | 205,165 |
| 12 | unit | `T7_U_W26433d17672_L4d1_H17d4_C3x2d1` | [4, 17/4] | [1, 2] | 18 | 51,916 |
| 13 | unit | `T7_U_W26433d17672_L5d2_H3d1` | [5/2, 3] | [1, inf] | 717 | 2,854,699 |
| 14 | unit | `T7_U_W26433d17672_L7d2_H15d4_C3x2d1` | [7/2, 15/4] | [1, 2] | 19 | 45,202 |
| 15 | unit | `T7_U_W26433d17672_L7d2_H15d4_O3x34d1` | [7/2, 15/4] | [34, inf] | 1 | 416 |
| 16 | unit | `T7_U_W26433d17672_L9d2_H19d4_C3x2d1` | [9/2, 19/4] | [1, 2] | 22 | 85,292 |
| 17 | slab | `T7S_A11d2_B6d1_Mnone` | [11/2, 6] | [1, inf] | 54 | 196,848 |
| 18 | slab | `T7S_A5d1_B11d2_Mnone` | [5, 11/2] | [1, inf] | 115 | 493,802 |
| 19 | slab | `T7S_A6d1_B47d7_Mnone` | [6, 47/7] | [1, inf] | 129 | 553,111 |
| 20 | slab | `T7S_A9d1_B79d7_M89d9` | [9, 79/7] | [1, 89/9] | 69 | 281,951 |
| 21 | slab | `T7Z_A13d4_B7d2_N11d1_M14d1` | [13/4, 7/2] | [11, 14] | 13 | 46,633 |
| 22 | slab | `T7Z_A13d4_B7d2_N14d1_M18d1` | [13/4, 7/2] | [14, 18] | 30 | 77,757 |
| 23 | slab | `T7Z_A13d4_B7d2_N18d1_M22d1` | [13/4, 7/2] | [18, 22] | 38 | 165,066 |
| 24 | slab | `T7Z_A13d4_B7d2_N2d1_M8d1` | [13/4, 7/2] | [2, 8] | 9 | 23,563 |
| 25 | slab | `T7Z_A13d4_B7d2_N8d1_M11d1` | [13/4, 7/2] | [8, 11] | 22 | 27,156 |
| 26 | slab | `T7Z_A15d4_B4d1_N13d1_M16d1` | [15/4, 4] | [13, 16] | 129 | 451,184 |
| 27 | slab | `T7Z_A15d4_B4d1_N16d1_M19d1` | [15/4, 4] | [16, 19] | 177 | 692,027 |
| 28 | slab | `T7Z_A15d4_B4d1_N19d1_M22d1` | [15/4, 4] | [19, 22] | 351 | 1,278,737 |
| 29 | slab | `T7Z_A15d4_B4d1_N22d1_M25d1` | [15/4, 4] | [22, 25] | 368 | 1,279,910 |
| 30 | slab | `T7Z_A15d4_B4d1_N25d1_M27d1` | [15/4, 4] | [25, 27] | 938 | 2,321,797 |
| 31 | slab | `T7Z_A15d4_B4d1_N27d1_M29d1` | [15/4, 4] | [27, 29] | 1882 | 4,072,741 |
| 32 | slab | `T7Z_A15d4_B4d1_N29d1_M36d1` | [15/4, 4] | [29, 36] | 1 | 564 |
| 33 | slab | `T7Z_A15d4_B4d1_N2d1_M13d1` | [15/4, 4] | [2, 13] | 82 | 276,111 |
| 34 | slab | `T7Z_A17d4_B9d2_N2d1_Mnone` | [17/4, 9/2] | [2, inf] | 34 | 85,219 |
| 35 | slab | `T7Z_A19d4_B5d1_N2d1_Mnone` | [19/4, 5] | [2, inf] | 46 | 160,996 |
| 36 | slab | `T7Z_A3d1_B13d4_N11d1_M14d1` | [3, 13/4] | [11, 14] | 14 | 42,682 |
| 37 | slab | `T7Z_A3d1_B13d4_N14d1_M18d1` | [3, 13/4] | [14, 18] | 26 | 93,946 |
| 38 | slab | `T7Z_A3d1_B13d4_N18d1_M22d1` | [3, 13/4] | [18, 22] | 41 | 171,308 |
| 39 | slab | `T7Z_A3d1_B13d4_N2d1_M8d1` | [3, 13/4] | [2, 8] | 11 | 23,332 |
| 40 | slab | `T7Z_A3d1_B13d4_N8d1_M11d1` | [3, 13/4] | [8, 11] | 15 | 28,895 |
| 41 | slab | `T7Z_A47d7_B9d1_Nnone_Mnone` | [47/7, 9] | [1, inf] | 46 | 167,661 |
| 42 | slab | `T7Z_A4d1_B17d4_N2d1_Mnone` | [4, 17/4] | [2, inf] | 40 | 129,016 |
| 43 | slab | `T7Z_A7d2_B15d4_N13d1_M16d1` | [7/2, 15/4] | [13, 16] | 15 | 49,524 |
| 44 | slab | `T7Z_A7d2_B15d4_N16d1_M19d1` | [7/2, 15/4] | [16, 19] | 23 | 60,839 |
| 45 | slab | `T7Z_A7d2_B15d4_N19d1_M22d1` | [7/2, 15/4] | [19, 22] | 27 | 123,136 |
| 46 | slab | `T7Z_A7d2_B15d4_N22d1_M28d1` | [7/2, 15/4] | [22, 28] | 88 | 476,366 |
| 47 | slab | `T7Z_A7d2_B15d4_N28d1_M34d1` | [7/2, 15/4] | [28, 34] | 158 | 805,744 |
| 48 | slab | `T7Z_A7d2_B15d4_N2d1_M13d1` | [7/2, 15/4] | [2, 13] | 13 | 59,657 |
| 49 | slab | `T7Z_A9d2_B19d4_N2d1_Mnone` | [9/2, 19/4] | [2, inf] | 21 | 77,676 |

## 5. What the CI run did

* Plan: `n6gen` writes per statement a plan of parts (at most 15,000 leaves); `pack.py` packs parts into chunk jobs of 4 lanes (cost = leaves + 200 per part, longest first).
* `base` job: Lean sources scanned for `sorry`, `native_decide`, `axiom`, `ofReduceBool` (none), base modules compiled with Mathlib from the official cache (ledger `data/manifests/ledger-base.tsv`, 80 modules).
* chunk jobs (no Mathlib, `lean` only): per part regenerate the bundle, compile `P<g>` with `lean -o`, write one ledger line (statement, part, module, source sha256, bundle sha256, olean sha256, generation seconds, Lean seconds, peak KB, run id, attempt), delete the bundle and the private olean, pack the public olean.
* `final` job: unpack all chunk olean archives; for every part, exactly one ledger line, the source `P<g>.lean` and the olean on disk hash to the ledger values; the ledger belongs to the runs given (`LEDGER_RUN`); negative controls on real unit-statement slices (12 corrupted slices, one token mutated per category, must evaluate to `false` in the kernel; 4 untouched slices must evaluate to `true`); unpack and verify the `N_6` closure (3 hash lists; 0 mismatches); regenerate the glue from the statement table; compile the 52 assembly, glue and final modules (`ledger-asm.tsv`); print the axioms of the four theorems (`data/ci_logs/axioms.txt`).
* Reuse of earlier results: the final job read the base and chunk artifacts of run 52160712006 and the chunk 16 artifacts of run 52257337544 (mode `finalonly`, `src_run_id`, `extra_run_id`); every ledger line carries the run that produced it.

## 6. Assumptions and gaps

See the README, "Scope". In short: (1) the dictionary reading of `worstTime 6 (1/8)` as Dubats' `S_7`; (2) the `N_5`/`N_6` closure taken from earlier replays (9,058 oleans, hash-pinned, not recompiled, sources not in this repository); (3) tiles, slab lemma, cover table, composition and the lower bound `TLB.D6` are earlier Lean files carried over unchanged; their docstrings still carry the stale line "WRITTEN, NOT COMPILED"; (4) generators and statement scripts reviewed by working sessions, not by Lean; (5) not peer reviewed. The value `26433/17672` is therefore verified in Lean modulo these items.

## 7. Cost and incidents (plumbing only; no statement was ever weakened)

* About 137 job-hours of 4-vCPU public runners: chunk run 52160712006 118.7 h (base, 30 chunk jobs; chunk 16 cancelled after 5 h 45 min), rerun 52257337544 18.5 h (16 single-lane sub-jobs, 3 h 36 min wall), rehearsal 0.3 h, two final jobs 0.2 h. Measured kernel cost: about 10 ms per leaf per lane locally, about 41 ms per leaf under 4 lanes on the runners.
* Chunk 16 contained the heaviest parts (one part took 12,183 s at 12 GB peak); it exceeded the 345 min job limit without any Lean error. Fix: mode `rerun`, the chunk's parts split round-robin into 16 single-lane sub-jobs of the same plan and certificates, each with its ledger and olean archive; the final job takes the ledger from both runs.
* The first final job (run 52291955941) failed because the generated glue module used a free variable inside `decide`; the glue generator now emits complete key lists and the glue is regenerated in the final job (commit `b64d855`). No Lean source of a statement changed.
* Other plumbing: stream archives without macOS metadata members; the closure released in parts of at most 80 MB; the job matrix capped at 6 parallel jobs (shared account slots); `max-parallel` changes.
* The CI repository was public from 2026-12-27 19:35 UTC (free minutes) and private again on 2026-12-28; it stays private.

## 8. Credit

Dubats introduced the sequence `S_k` (manuscript in GitHub history from 2026-12-23 00:06 UTC; Lean package from 2026-12-24). This record is a Lean check, for the definition `Bridge.dubatsS`, of the value stated in the theorem above, modulo the items in section 6. Rifford's covering problem and the numbers `N_5 = 2`, `N_6 = 2` (public repositories `ElVec1o/rifford-n5-lean`, `ElVec1o/rifford-n6`) are the starting point of the closure layers.
