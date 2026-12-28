# Changes against the CI repository `lrc-s7-lean-replay` (head `b64d855`)

* Lean sources under `lean/LRSpectrumFull/`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`: unchanged (`git archive` of the CI head; sha256 in `data/manifests/lean_sources.sha256`). Their docstrings contain relative development-tree paths and stale status lines ("WRITTEN, NOT COMPILED"); not edited, to stay byte-identical.
* `gen/`, `scripts/`, `.github/workflows/s7-replay.yml`, `data/*.sha256`: unchanged. The scripts default to `$GITHUB_REPOSITORY` for the release assets, so a copy of this repository reads its own releases.
* Added: `docs/TECHNICAL_NOTE.md`, `data/statements.tsv`, `data/manifests/`, `data/ci_logs/`, `LICENSES/`, `CITATION.cff`, `.zenodo.json`, `.github/workflows/validate.yml`, this file.
* Replaced: `README.md` (the CI repository's), `LICENSE.md`.
* Not included: the machine-local statement table `out/stmts.tsv` (it contains local paths); `data/statements.tsv` is derived from it.
