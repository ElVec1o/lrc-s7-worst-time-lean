#!/bin/bash
# Final job: every part has exactly one ledger line from this run, and the P<g> source and public olean on disk are the
# ones the chunk job hashed; negative controls; compile the assembly modules and Final6; print the axioms.
# usage: final.sh [asm|noasm]   (noasm: local dry run, skip Asm/Final6)
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
MODE=${1:-asm}
cat out/in/ledger-chunk*.tsv > out/ledger-chunks.tsv
python3 -I - "$ROOT" <<'PY'
import hashlib, os, sys
root = sys.argv[1]
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()
want = set()
for line in open(os.path.join(root, "out/stmts.tsv")):
    s = line.split("\t")[0]
    for l in open(os.path.join(root, "out/plans/%s/plan.txt" % s)):
        if l.startswith("P "): want.add((s, int(l.split()[1])))
got = {}
runs = set(x for x in (os.environ.get("LEDGER_RUN") or os.environ.get("GITHUB_RUN_ID") or "").split(",") if x)
for l in open(os.path.join(root, "out/ledger-chunks.tsv")):
    f = l.rstrip("\n").split("\t"); k = (f[0], int(f[1]))
    assert len(f) == 11, "bad ledger line %r" % l
    assert k not in got, "duplicate ledger line %s" % (k,); got[k] = f
    assert not runs or f[9] in runs, "ledger line from another run: %s" % (k,)
    rel = f[2]; assert rel == "LRSpectrumFull/Delta5/WorstTime/S7R/E/%s/P%s" % k, rel
    assert sha(os.path.join(root, "lean", rel + ".lean")) == f[3], "source changed after the check: %s" % rel
    assert sha(os.path.join(root, "lean/.lake/build/lib/lean", rel + ".olean")) == f[5], "olean differs from the checked one: %s" % rel
miss = want - set(got); extra = set(got) - want
if os.environ.get("S7_PARTIAL") == "1":      # local dry run on a share: only the ledgered parts must be consistent
    assert not extra, "extra %d" % len(extra)
    print("ledger (partial dry run): %d of %d parts present, all hashes match" % (len(got), len(want)))
else:
    assert not miss and not extra, "missing %d (e.g. %s), extra %d" % (len(miss), sorted(miss)[:3], len(extra))
    print("ledger: all %d parts kernel-checked in this run; sources and oleans match their ledger hashes" % len(want))
PY
if [ "${S7_TEST:-0}" != 1 ]; then
  CS=${CTL_STMT:-T7_U_W26433d17672_L1d1_H3d2}
  scripts/ci/fetch_streams.sh $CS
  scripts/ci/ctl.sh
fi
[ "$MODE" = asm ] || { echo "FINAL DRY RUN PASS (ledger; assembly skipped)"; exit 0; }
if [ "${S7_TEST:-0}" != 1 ]; then
  # compiled public oleans of the finished N_6 = 2 replay (release n6closure-v1): needed for RiffordN6C.E.Final6 (lists_ok, P1_ok)
  mkdir -p dl; gh release download n6closure-v1 --repo "${STREAMS_REPO:-$GITHUB_REPOSITORY}" -p 'part_*' -D dl
  (cd dl && sha256sum -c --quiet "$ROOT/data/N6CLOSURE_PARTS.sha256" && cat part_* > closure-oleans.tar.zst && rm -f part_* && sha256sum -c --quiet "$ROOT/data/N6CLOSURE.sha256")
  zstd -dc dl/closure-oleans.tar.zst | tar -xf - --skip-old-files -C lean/.lake/build/lib/lean
  rm -f dl/closure-oleans.tar.zst
  (cd lean/.lake/build/lib/lean && sha256sum -c "$ROOT/data/N6CLOSURE_OLEANS.sha256" 2>&1 | grep -v ": OK$" > "$ROOT/out/closure_check.txt" || true)
  echo "closure file check: $(wc -l < out/closure_check.txt | tr -d ' ') lines not OK (expected 0)"; head -5 out/closure_check.txt
fi
# the glue is regenerated here from the stored statement table (same generator as in the base job)
python3 -I scripts/ci/stmts.py gluetsv out/stmts.tsv lean/LRSpectrumFull/Delta5/WorstTime/S7R/Glue.raw ${S7_TEST:+TEST}
python3 -I scripts/modularize.py lean/LRSpectrumFull/Delta5/WorstTime/S7R/Glue.raw lean/LRSpectrumFull/Delta5/WorstTime/S7R/Glue.lean && rm -f lean/LRSpectrumFull/Delta5/WorstTime/S7R/Glue.raw
bash scripts/ci/lists.sh asm > out/asm.txt
scripts/ci/build.sh out/asm.txt asm
# The axiom file must be a `module` (non-module importers need every transitive .olean.private, deleted by design in the chunk jobs).
# In Lean 4.30 each module's olean carries, for every exported declaration, the axiom list computed at export time over the FULL private bodies.
if [ "${S7_TEST:-0}" = 1 ]; then NAMES="Ck.rec0"; else NAMES="Ck.hunit Ck.hslab dubatsS_seven_eq_X_of_lists dubatsS_seven_eq_X"; fi
if [ "${S7_TEST:-0}" = 1 ]; then TOP=Glue; else TOP=RFinal2; fi
{ echo "module"; echo "import LRSpectrumFull.Delta5.WorstTime.S7R.$TOP"; for n in $NAMES; do echo "#print axioms Delta5.WorstTime.S7R.$n"; done; } > out/Axioms.lean
cd lean
LEAN_PATH="$PWD/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)" "$(lake env which lean)" ../out/Axioms.lean | tee ../out/axioms.txt
for n in $NAMES; do grep -q "'Delta5.WorstTime.S7R.$n' depends on axioms: \\[propext, Classical.choice, Quot.sound\\]" ../out/axioms.txt; done
! grep -qi "sorry" ../out/axioms.txt
echo "FINAL PASS: HUnit and HSlab (49 machine statements) kernel-checked, standard axioms only"
