#!/bin/bash
# Module lists.  usage: lists.sh base|asm  -> stdout, one module per line, dependency order
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
P=LRSpectrumFull; Q=$P.Delta5.WorstTime.S7R
case $1 in
base)
  python3 -I - <<'PY'
import re, os
src = "lean"; seen = set(); order = []
def imps(m):
    p = os.path.join(src, m.replace('.', '/') + '.lean')
    return re.findall(r'^\s*(?:public\s+)?import\s+(\S+)', open(p).read(), re.M)
def visit(m):
    if m in seen: return
    seen.add(m)
    if not m.startswith('LRSpectrumFull'): return
    for x in imps(m): visit(x)
    order.append(m)
for r in ["LRSpectrumFull.Delta5.WorstTime.S7R.RLoadE", "LRSpectrumFull.Delta5.WorstTime.S7R.RGlue", "LRSpectrumFull.Delta5.WorstTime.S7.Final"]: visit(r)
print("\n".join(order))
PY
  cut -f1 out/stmts.tsv | while read -r s; do echo $Q.E.$s.G; done ;;
asm)
  cut -f1 out/stmts.tsv | while read -r s; do echo $Q.E.$s.Asm; done
  echo $Q.Glue; [ "${S7_TEST:-0}" = 1 ] || { echo $Q.RFinal; echo $Q.RFinal2; } ;;
esac
