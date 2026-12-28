#!/bin/bash
# Plan every statement of the table (n7gen), write the generated Lean modules (E/<NAME>/{G,P<g>,Asm}.lean) under LEANROOT and
# pack the parts into jobs.   usage: plan.sh STREAMS_COLON_LIST LEANROOT NJOBS LANES PBUDGET [TEST]
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
STREAMS=$1; LEANROOT=$2; NJ=${3:-30}; LANES=${4:-2}; PB=${5:-15000}; TEST=$6
B=${B:-gen/target/release/n6gen}; mkdir -p out/plans
python3 -I scripts/ci/stmts.py tsv "$STREAMS" $TEST > out/stmts.tsv
while IFS=$'\t' read -r name dir sexpr kind key par; do
  $B "$dir" plan=$ROOT/out/plans/$name pbudget=$PB | tail -1
  $B lean=$LEANROOT stmt=$name plan=$ROOT/out/plans/$name "sexpr=$sexpr" datapfx=${DATAPFX:-..}/out/plans/$name
done < out/stmts.tsv
G=$LEANROOT/LRSpectrumFull/Delta5/WorstTime/S7R/Glue.lean
python3 -I scripts/ci/stmts.py glue "$STREAMS" $G.raw $TEST
python3 -I scripts/modularize.py $G.raw $G && rm -f $G.raw
python3 -I scripts/ci/pack.py out "$NJ" "$LANES"
