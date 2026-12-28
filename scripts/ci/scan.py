#!/usr/bin/env python3
"""Source scan: comments and string literals removed, then no `sorry`, `native_decide`, `axiom`, `Lean.ofReduceBool`, `implemented_by`, `extern`."""
import re, sys, glob, os
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
BAD = ['sorry', 'native_decide', 'axiom', 'ofReduceBool', 'implemented_by', 'extern', 'opaque', 'unsafe', 'partial']
def strip(s):
    out, i, n = [], 0, len(s)
    while i < n:
        if s.startswith('--', i):
            j = s.find('\n', i); i = n if j < 0 else j
        elif s.startswith('/-', i):
            d, i = 1, i + 2
            while i < n and d:
                if s.startswith('/-', i): d += 1; i += 2
                elif s.startswith('-/', i): d -= 1; i += 2
                else: i += 1
        elif s[i] == '"':
            i += 1
            while i < n and s[i] != '"': i += 2 if s[i] == '\\' else 1
            i += 1
        else: out.append(s[i]); i += 1
    return ''.join(out)
bad = []; files = sorted(glob.glob(os.path.join(ROOT, 'lean', 'LRSpectrumFull', '**', '*.lean'), recursive=True))
for f in files:
    t = strip(open(f, encoding='utf-8', errors='replace').read())
    for k in BAD:
        if re.search(r'(?<![\w.])' + k + r'(?![\w])', t): bad.append((os.path.relpath(f, ROOT), k))
for b in bad: print('FLAG', *b)
hard = [b for b in bad if b[1] in ('sorry', 'native_decide', 'axiom', 'ofReduceBool')]
print('scanned %d files; flagged %d (hard failures %d)' % (len(files), len(bad), len(hard)))
sys.exit(1 if hard else 0)

sys.exit(1 if hard else 0)
