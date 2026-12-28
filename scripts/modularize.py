#!/usr/bin/env python3
"""Header transform to the Lean module system (the only change against the development-tree files):
`module`, `import X` -> `public import X`, and `@[expose] public section` after the import block. Usage: modularize.py IN OUT"""
import sys, re
t = open(sys.argv[1]).read()
if t.lstrip().startswith("module"):
    open(sys.argv[2], "w").write(t); sys.exit(0)
lines = t.split("\n"); head = []; imps = []; i = 0; incomment = False
while i < len(lines):
    l = lines[i]
    if incomment:
        head.append(l)
        if "-/" in l: incomment = False
        i += 1; continue
    if l.strip() == "" or l.strip().startswith("--"):
        head.append(l); i += 1; continue
    if l.strip().startswith("/-"):
        head.append(l)
        if "-/" not in l[l.index("/-") + 2:]: incomment = True
        i += 1; continue
    m = re.match(r"import\s+(\S+)\s*$", l)
    if m: imps.append(m.group(1)); i += 1; continue
    break
rest = "\n".join(lines[i:])
out = "module\n\n" + "\n".join("public import " + x for x in imps) + "\n\n" + "\n".join(head).strip("\n") + "\n\n@[expose] public section\n\n" + rest
open(sys.argv[2], "w").write(out)
