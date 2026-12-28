#!/bin/bash
# Negative controls (final job). Regenerates the NPARTS smallest non-empty parts of a unit statement (CTL_STMT), mutates one
# token per category (ctl.py) and compiles out/ctl/Ctl.lean: every `n6_neg` is `chkSlice ... = false` by `Eq.refl false`
# (the kernel must evaluate the checker on the corrupted data to false), every `n6_pos` the untouched slice `= true`.
# Needs: base oleans (RCk, RAsmDefs, RLoadE, E.<stmt>.G), gen binary, the streams of <stmt>, lean/.../S7R/{RLoad,RCtlLoad}.lean.
# usage: ctl.sh [NPARTS=6]   -> out/ctl/ctl.log ; prints CONTROLS PASS
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
NP=${1:-6}; B=$ROOT/gen/target/release/n6gen; C=$ROOT/out/ctl; mkdir -p "$C" out/logs
CS=${CTL_STMT:-T7_U_W26433d17672_L1d1_H3d2}; NS=Delta5.WorstTime.S7R.E.$CS
dir=$(awk -F'\t' -v s="$CS" '$1==s{print $2}' out/stmts.tsv)
# the NP smallest parts with at least 200 leaves (plan line: P g src off end pre leaves)
sel=$(awk '$1=="P" && $7>=200 {print $7, $2}' out/plans/$CS/plan.txt | sort -n | awk -v n="$NP" 'NR<=n {print $2}')
args=()
for g in $sel; do
  "$B" "$dir" part="$ROOT/out/plans/$CS" parts="$g" > "out/logs/ctl-gen-$g.log" 2>&1 || { cat "out/logs/ctl-gen-$g.log"; exit 1; }
  mv "out/plans/$CS/p$g.bin" "$C/p$g.bin"; rm -f "out/plans/$CS/p$g.bin.txt"; args+=("$g:$C/p$g.bin")
done
python3 -I scripts/ci/ctlplan.py "$C" "$C/Ctl.lean" "$NS.S" "$NS.G" 7 1 "${args[@]}" | tee "$C/plan.txt"
want=$(awk -F= '/^controls=/{print $2}' "$C/plan.txt"); wpos=$(awk -F= '/^positives=/{print $2}' "$C/plan.txt")
# RLoad and RCtlLoad are non-module helpers (not part of the proof); compile them
cd lean; OUT=.lake/build/lib/lean
if [ "${NOLAKE:-0}" = 1 ]; then LP="${LEAN_LP:-}"; LEAN="$(elan which lean)"; else LP=":$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"; fi
for m in RLoad RCtlLoad; do
  rel=LRSpectrumFull/Delta5/WorstTime/S7R/$m
  [ -e "$OUT/$rel.olean" ] || LEAN_PATH="$PWD/$OUT$LP" "$LEAN" -R . -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$rel.lean" < /dev/null
done
LEAN_PATH="$PWD/$OUT$LP" "$LEAN" "$C/Ctl.lean" < /dev/null > "$C/ctl.log" 2>&1 || { cat "$C/ctl.log"; echo "CONTROLS FAIL (compile)"; exit 1; }
! grep -q "error" "$C/ctl.log" || { cat "$C/ctl.log"; echo "CONTROLS FAIL"; exit 1; }
neg=$(grep -c "NEG CtlG" "$C/ctl.log" || true); pos=$(grep -c "POS CtlG" "$C/ctl.log" || true)
cat "$C/ctl.log"
[ "$neg" = "$want" ] && [ "$pos" = "$wpos" ] || { echo "CONTROLS FAIL: $neg/$want negatives, $pos/$wpos positives logged"; exit 1; }
rm -f "$C"/*.bin
echo "CONTROLS PASS: $neg corrupted slices rejected by the kernel, $pos untouched slices accepted"
