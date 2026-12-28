# lrc-s7-worst-time-lean

Lean 4 kernel replay of the 49 machine statements behind `Bridge.dubatsS 7 = 26433/17672`, the worst first lonely time of seven runners at level 1/8, in the notation of Dubats' sequence `S_k`.
Author: Vico Bonfioli (GitHub: ElVec1o). The Lean text, the certificate generators and this text were produced by Anthropic Claude models under the author's direction. **Not peer reviewed.**

## Claim (exact statement)

Lean 4.30.0 with Mathlib accepts, with only the standard axioms `propext`, `Classical.choice`, `Quot.sound`, and **with no hypotheses on the 49 machine statements**,

```
Delta5.WorstTime.S7R.dubatsS_seven_eq_X : Bridge.dubatsS 7 = 26433 / 17672
```

(in `lean/LRSpectrumFull/Delta5/WorstTime/S7R/RFinal2.lean`). Here `worstTime d delta` is the supremum, over all `d` speeds `>= 1` next to a base runner of speed 1, of the first time `t >= 0` (in laps of the base runner) at which every one of the `d+1` runners is at distance `>= delta` from an integer (closed condition, common start), and `Bridge.dubatsS k := worstTime (k-1) (1/(k+1))`, so `Bridge.dubatsS 7 = worstTime 6 (1/8)`.
Dictionary (dated facts only): Dubats' `S_k` is our `T_(k-1)(1/(k+1)) = worstTime (k-1) (1/(k+1))`. The reading of `worstTime 6 (1/8)` as Dubats' `S_7` is a reading of definitions, not a Lean statement.

The 49 machine statements are the 16 unit statements `HUnit` and the 33 slab statements `HSlab` that `Delta5.WorstTime.S7.worstTime_six_le_X` takes as explicit hypotheses (table: `data/statements.tsv`, `docs/TECHNICAL_NOTE.md`). Here they are theorems (`S7R.Ck.hunit`, `S7R.Ck.hslab`), proved by the Lean kernel from 6,302 parts with 20,114,769 leaves, each leaf a `decide +kernel`-style check of a certificate fact generated from hash-pinned certificate streams. The remaining three inputs of the composition (the two search statements `hL : St 4 L23`, `hP1 : P1_stmt` and the 50 list statements `hT0`) are discharged from the finished `N_6 = 2` replay (see Scope).

## The CI run

GitHub Actions (public runners, `ubuntu-24.04`, 4 vCPU), workflow `.github/workflows/s7-replay.yml`, in the private CI repository `lrc-s7-lean-replay` (it stays private; this repository is the clean public record of its sources and logs):

| item | value |
|---|---|
| final job (the claim) | run **52293637132**, mode `finalonly`, success, log `data/ci_logs/final_job_run52293637132.log`: "ledger: all 6302 parts kernel-checked in this run; sources and oleans match their ledger hashes", "CONTROLS PASS: 12 corrupted slices rejected by the kernel, 4 untouched slices accepted", "closure file check: 0 lines not OK", "FINAL PASS" |
| chunks | run 52160712006 (`full`: base, 30 chunk jobs of 4 lanes; 29 succeeded, chunk 16 was cancelled at the 345 min job limit) and run 52257337544 (`rerun`: chunk 16 redone as 16 single-lane sub-jobs, all success, 3 h 36 min wall) |
| earlier runs (not part of the claim) | 52157704685 (rehearsal on a test statement, success); 52291955941 (first final job, failed on a plumbing error in the generated glue, see technical note) |
| parts, leaves | 6,302 parts, 20,114,769 leaves, one ledger line per part (source sha256 and olean sha256): `data/manifests/ledger-chunks.tsv`; the 52 assembly, glue and final modules: `data/manifests/ledger-asm.tsv`; base modules: `data/manifests/ledger-base.tsv` |
| axioms | `data/ci_logs/axioms.txt`: `S7R.Ck.hunit`, `S7R.Ck.hslab`, `S7R.dubatsS_seven_eq_X_of_lists`, `S7R.dubatsS_seven_eq_X`, each `[propext, Classical.choice, Quot.sound]`; no `sorry`, no `native_decide` (source scan in the base job, `scripts/ci/scan.py`) |
| cost | about 137 job-hours of 4-vCPU runners (118.7 h + 18.5 h for the two chunk runs, about 5.8 h of it on the cancelled chunk, plus 0.3 h rehearsal and 0.2 h final jobs); job tables `data/ci_logs/jobs_run*.tsv` |

Lane layout: chunk jobs of 4 `lean` processes (one per vCPU), parts of at most 15,000 leaves, planned by `scripts/ci/plan.sh` / `pack.py`; the final job unpacks all chunk olean archives, checks every ledger line against the files on disk, runs negative controls on real unit-statement slices, unpacks the `N_6` closure, compiles the assembly modules, and prints the axioms.

## Scope: what is covered and what is not

Covered: the theorem above, from the Lean sources in `lean/LRSpectrumFull/`, the certificate streams (release assets, sha256-pinned in `data/STREAMS_ARCHIVES.sha256` and `data/STREAMS.sha256`), the `N_6` closure files (release assets, pinned), and the Lean/Mathlib toolchain pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`.

Not covered or taken as given, stated plainly:

1. **Dictionary.** Reading `worstTime 6 (1/8)` (`Bridge.dubatsS 7`) as Dubats' `S_7`, and the fact that `worstTime`, `UnitWin`, `SlabStmt` formalise the intended problem, are readings of definitions, not theorems.
2. **`N_5 = 2` and `N_6 = 2` inputs were not recompiled here.** The search statements `hL`, `hP1` and the 50 list statements `hT0` come from `RiffordN6.Ck.lists_ok` and `RiffordN6.Ck.P1_ok`, theorems of the earlier `N_6` kernel replay. Their compiled oleans (module form; 9,058 files: 4,387 `RiffordN5`, 4,659 `RiffordN6C`, and 12 others) were taken from that replay's CI artifacts (the `N_5` part from the public run 48360829743 of `ElVec1o/rifford-n5-lean`, the `N_6` part from run 52002935388 of a private CI repository), packed as 10 parts of at most 80 MB, and are included as release assets (`part_00` .. `part_09`, pinned in `data/N6CLOSURE_PARTS.sha256`, `data/N6CLOSURE.sha256`, `data/N6CLOSURE_OLEANS.sha256`). The final job verifies them; it does not recompile them. Their sources are not in this repository; the `N_5 = 2` and `N_6 = 2` results are in the public repositories `ElVec1o/rifford-n5-lean` and `ElVec1o/rifford-n6`.
3. **Earlier-seat Lean pieces carried over unchanged.** In this repository and compiled in this chain, standard axioms: tiles Lemma U and `W_3` (`S7/Tiles.lean`; explicit hypotheses `hL`, `hP1`, discharged by item 2), the slab lemma (`S7/Slab.lean`), the cover table and its decidable tiling proof `cols_ok` (`S7/Cover.lean`), the composition `S7/Compose.lean`, `S7/Final.lean`, and the lower bound `Delta5.New.TLB.D6.lower : LowerBound 6 (1/8) (26433/17672)` (`New/TLB/D6.lean`). They were written and compiled in the author's development tree before this replay and are not re-derived here. Their module headers still say "WRITTEN, NOT COMPILED" (the files are byte-identical to the compiled ones and were not touched); they were compiled in the CI chain.
4. **Generators and statements are untrusted.** The Rust generator `gen/` (`n6gen`), the statement table script `scripts/ci/stmts.py` and the certificate generators of the streams were reviewed by working sessions (Claude models under the author's direction), not by Lean. Every certificate fact is re-checked by the kernel; a wrong generator would produce a different (failing or irrelevant) theorem, not an unsound one. What Lean does not check is that the id-to-parameter map of `stmts.py` is the one the engine meant; the parameters are re-derived in Lean from the statement table by `decide`, so this does not enter the soundness of the final theorem.
5. **Not peer reviewed.** The exact value `S_7 = 26433/17672` is therefore **verified in Lean modulo the items above**, not claimed as an unconditional proof; nothing here asserts priority.
6. Run artifacts on GitHub expire; the oleans (many GB) are not stored here; they are reproducible and the ledgers list their sha256.

## Contents

* `lean/`: Lake project (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`) and `LRSpectrumFull/`: `Delta5/WorstTime/{Basic,Defs,Bridge}.lean`, `Delta5/WorstTime/S7/*.lean` (tiles, slab lemma, cover table, composition), `Delta5/WorstTime/S7R/*.lean` (the scale-generalised `N_6` checker `Ck` and soundness `RSoundA`-`RSoundF`, root-cell bridges `RRootU`/`RRootS`, `RGlue`, `RFinal`, `RFinal2`), `Delta5/New/TLB/{Step,D6}.lean`, `Delta5/TheoremT.lean`, `CoveringAtInfinity.lean`, `RiffordN5/{Rules,Multi}.lean`, `RiffordN6/{Rules,Cluster,Main}.lean`. These files are byte-identical to those compiled on CI (head `b64d855` of the CI repository; sha256 list `data/manifests/lean_sources.sha256`, checked by the validate workflow). The 6,302 generated part modules `S7R/E/<id>/P<g>.lean` and the assembly and glue modules are produced on CI by `n6gen` and `scripts/ci/stmts.py` and are identified by sha256 in the ledgers.
* `gen/`: the generator `n6gen` (`cargo build --release --locked`). Untrusted by design.
* `scripts/ci/`, `scripts/modularize.py`, `.github/workflows/s7-replay.yml`: the CI scripts and workflow exactly as run. `.github/workflows/validate.yml`: light check (no Lean) of the manifests.
* `data/`: `statements.tsv` (the 49 statements with parts and leaves), `STREAMS_ARCHIVES.sha256` and `STREAMS.sha256` (pins of the 50 stream archives and their members), `N6CLOSURE*.sha256`, `manifests/` (ledgers, Lean source hashes, `SHA256SUMS` of the assets), `ci_logs/` (final job log, axioms, job tables).
* `docs/TECHNICAL_NOTE.md`: what was checked, certificate formats, frames, the 49 statements, assumptions, cost, incidents.
* Release assets of the GitHub release `v1.0.0` (Zenodo archives only the source zip; the assets live on GitHub): the 50 certificate stream archives `s7_<id>.tar.zst` (about 56 MB; 49 statements and 1 test statement) and the 10 closure parts `part_00` .. `part_09` (about 790 MB), with `SHA256SUMS`.

## Reproduce

Full reproduction costs about 137 job-hours of 4-vCPU GitHub runners (the plan itself needs about 60 to 120; the cancelled chunk shows the heaviest parts need a 6 h job limit or sub-jobs). In a copy of this repository on GitHub Actions (public repository for free minutes): create the releases `streams-v1` (assets `s7_*.tar.zst`) and `n6closure-v1` (assets `part_*`) in the copy from the assets of the `v1.0.0` release (the scripts read them from `$GITHUB_REPOSITORY`, tags `streams-v1`, `n6closure-v1`); run workflow `s7-replay`, mode `full` with `jobs = 30`, `lanes = 4`, `pbudget = 15000`; redo a chunk that hits the time limit with mode `rerun` (`chunk`, `nsub`); finally mode `finalonly` with `src_run_id` the full run and `extra_run_id` the rerun. `mode rehearsal` runs the test statement through all stages in about 20 minutes.

Checking the statement alone is not feasible on a normal machine; use the workflow.

## Licence and citation

Code (Rust, scripts, workflow, Lean sources): Apache-2.0. Text and data: CC-BY-4.0. See `LICENSE.md`, `LICENSES/Apache-2.0.txt`, `CITATION.cff`. If you use this record, cite the Zenodo record of release v1.0.0, DOI 10.5281/zenodo.25724702 (concept DOI 10.5281/zenodo.25724701); it archives the source zip; the assets are on the GitHub release of the same tag. Credit Dubats for the sequence `S_k`, and Rifford for the covering numbers `N_k` on which the `N_5` and `N_6` layers rest.
