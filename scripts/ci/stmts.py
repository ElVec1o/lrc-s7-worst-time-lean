#!/usr/bin/env python3
"""Statement table of the S_7 replay (thin glue, no data processing).

  stmts.py tsv STREAMDIR [TEST]  print  NAME  CERTDIR  SEXPR  KIND(unit|slab)  KEY  PARAMS
                                  (the 49 table statements; TEST = print the single test statement instead)
  stmts.py glue STREAMDIR OUT.lean [TEST]   write the glue module (imports every E/<NAME>/Asm)

NAME = certificate id (a valid Lean identifier).  KEY = zlo zhi rlo rhi (scale 28 for z1, scale 9 for r_3, rhi 'none' = infinity).
The Lean side re-checks every numeric parameter by `decide`; this script is untrusted.
"""
import os, sys
from fractions import Fraction as Fr

def frac(s):
    a, b = s.split('d'); return Fr(int(a), int(b))

def hdr(d):
    r = {"wins": []}
    for l in open(os.path.join(d, "hdr.txt")):
        f = l.split()
        if not f: continue
        if f[0] in ("id", "mode", "n", "scale"): r[f[0]] = f[1]
        if f[0] == "win": r["wins"].append((int(f[1]), int(f[2]), int(f[3])))
    return r

def sexpr(d):
    h = hdr(d)
    q = int(h["scale"]); assert q % 8 == 0 and h["mode"] == "unit"
    w = ", ".join("(%d, %d, %d)" % x for x in h["wins"])
    return "Delta5.WorstTime.S7R.Ck.mkSt true %s %d [%s]" % (h["n"], q // 8, w)

def parse(i):
    """-> (kind, key, params-lean-term)"""
    p = i.split("_")
    if p[0] == "T7" and p[1] == "U":
        L = frac(p[3][1:]); H = frac(p[4][1:]); cap = low = None
        for t in p[5:]:
            k, rest = t[0], t[1:]; ii, ab = rest.split("x"); assert ii == "3"; a, b = ab.split("d")
            if k == "C": cap = (int(a), int(b))
            elif k == "O": low = (int(a), int(b))
            else: raise ValueError(i)
        zlo = 28 * L; zhi = 28 * H; assert zlo.denominator == 1 and zhi.denominator == 1
        rlo = 9 if low is None else 9 * Fr(*low); rhi = None if cap is None else 9 * Fr(*cap)
        rlo = Fr(rlo); assert rlo.denominator == 1 and (rhi is None or Fr(rhi).denominator == 1)
        opt = lambda o: "none" if o is None else "(some (%d, %d))" % o
        lc, ld = L.numerator, L.denominator; he, hf = H.numerator, H.denominator
        return ("unit", (int(zlo), int(zhi), int(rlo), None if rhi is None else int(rhi)),
                "%d %d %d %d %s %s" % (lc, ld, he, hf, opt(cap), opt(low)))
    if p[0] in ("T7Z", "T7S"):
        A = frac(p[1][1:]); B = frac(p[2][1:])
        N = M = None
        for t in p[3:]:
            if t == "Nnone" or t == "Mnone": continue
            if t[0] == "N": N = frac(t[1:])
            elif t[0] == "M": M = frac(t[1:])
            else: raise ValueError(i)
        zlo = 28 * A; zhi = 28 * B; assert zlo.denominator == 1 and zhi.denominator == 1
        rlo = 9 if N is None else 9 * N; rhi = None if M is None else 9 * M
        rlo = Fr(rlo); assert rlo.denominator == 1 and (rhi is None or Fr(rhi).denominator == 1)
        opt = lambda o: "none" if o is None else "(some (%d, %d))" % (o.numerator, o.denominator)
        return ("slab", (int(zlo), int(zhi), int(rlo), None if rhi is None else int(rhi)), "%s %s" % (opt(N), opt(M)))
    raise ValueError(i)

TABLE = (["T7_U_W26433d17672_L1d1_H3d2", "T7_U_W26433d17672_L3d2_H2d1", "T7_U_W26433d17672_L2d1_H5d2", "T7_U_W26433d17672_L5d2_H3d1"] +
  ["T7_U_W26433d17672_L%s_H%s_C3x2d1" % q for q in [("3d1","13d4"),("13d4","7d2"),("7d2","15d4"),("15d4","4d1"),("4d1","17d4"),("17d4","9d2"),("9d2","19d4"),("19d4","5d1")]] +
  ["T7_U_W26433d17672_L3d1_H13d4_O3x22d1", "T7_U_W26433d17672_L13d4_H7d2_O3x22d1", "T7_U_W26433d17672_L7d2_H15d4_O3x34d1", "T7_U_W26433d17672_L15d4_H4d1_O3x36d1"] +
  ["T7Z_A3d1_B13d4_N%sd1_M%sd1" % q for q in [(2,8),(8,11),(11,14),(14,18),(18,22)]] +
  ["T7Z_A13d4_B7d2_N%sd1_M%sd1" % q for q in [(2,8),(8,11),(11,14),(14,18),(18,22)]] +
  ["T7Z_A7d2_B15d4_N%sd1_M%sd1" % q for q in [(2,13),(13,16),(16,19),(19,22),(22,28),(28,34)]] +
  ["T7Z_A15d4_B4d1_N%sd1_M%sd1" % q for q in [(2,13),(13,16),(16,19),(19,22),(22,25),(25,27),(27,29),(29,36)]] +
  ["T7Z_A4d1_B17d4_N2d1_Mnone", "T7Z_A17d4_B9d2_N2d1_Mnone", "T7Z_A9d2_B19d4_N2d1_Mnone", "T7Z_A19d4_B5d1_N2d1_Mnone"] +
  ["T7S_A5d1_B11d2_Mnone", "T7S_A11d2_B6d1_Mnone", "T7S_A6d1_B47d7_Mnone", "T7Z_A47d7_B9d1_Nnone_Mnone", "T7S_A9d1_B79d7_M89d9"])
TEST = ["T7Z_A3d1_B13d4_N2d1_M4d1"]   # redundant pilot statement (6,003 nodes): end-to-end test only, not in the table

_IDX = {}
def find(root, i):
    if not _IDX:
        for r in root.split(":"):
            for n in sorted(os.listdir(r)):
                h = os.path.join(r, n, "hdr.txt")
                if os.path.isfile(h):
                    for l in open(h):
                        if l.startswith("id "): _IDX.setdefault(l.split()[1], os.path.join(r, n)); break
    if i not in _IDX: sys.exit("certificate directory not found: %s" % i)
    return _IDX[i]

def rows(root, test):
    out = []
    for i in (TEST if test else TABLE):
        d = find(root, i); kind, key, par = parse(i)
        out.append((i, d, sexpr(d), kind, key, par))
    return out

def glue(root, out, test, R=None):
    R = R if R is not None else rows(root, test); L = []
    L.append("import LRSpectrumFull.Delta5.WorstTime.S7R.RGlue")
    for r in R: L.append("import LRSpectrumFull.Delta5.WorstTime.S7R.E.%s.Asm" % r[0])
    L.append("\n/-! Generated glue (untrusted generator, every parameter re-checked by `decide`): the machine statements as records.\n"
             "`hunit`/`hslab` are `HUnit`/`HSlab` of `S7.Compose` (same bodies) for the table `cols`. -/\n")
    L.append("open CoveringAtInfinity\nnamespace Delta5.WorstTime.S7R.Ck\nopen Delta5.WorstTime.S7 (Col Band Kind cols RIn SlabStmt)\n")
    L.append("section\nvariable (hT0 : ∀ L ∈ table, RiffordN6.St (L.1 - 1) L.2)\ninclude hT0\n")
    ur, sr = [], []
    for k, (i, d, sx, kind, key, par) in enumerate(R):
        zlo, zhi, rlo, rhi = key; rh = "none" if rhi is None else "(some %d)" % rhi
        ns = "Delta5.WorstTime.S7R.E.%s" % i
        cov = "(cover_all (S := %s.S) (tabOK_of hT0 _) _ %s.G.len %s.parts 0 (nthC %s.G 0) rfl)" % (ns, ns, ns, ns)
        if kind == "unit":
            L.append("theorem rec%d : UnitBox ⟨%d, some %d, []⟩ ⟨%d, %s, Kind.unit⟩ :=\n  unit_of_cov _ _ %s (by decide) (nthC %s.G 0) (by decide +kernel) %s\n" % (k, zlo, zhi, rlo, rh, par, ns, cov))
            ur.append("⟨%d, %d, %d, %s, rec%d hT0⟩" % (zlo, zhi, rlo, rh, k))
        else:
            h = int(sx.split("mkSt true 6 ")[1].split()[0])
            L.append("theorem rec%d : SlabStmt ((%d : ℝ) / 28) ((%d : ℝ) / 28) (RIn ⟨%d, %s, Kind.slab⟩) :=\n  slab_of_cov ⟨%d, some %d, []⟩ ⟨%d, %s, Kind.slab⟩ %d (by decide) %s %d %s (by decide) (nthC %s.G 0) (by decide +kernel) %s\n" % (k, zlo, zhi, rlo, rh, zlo, zhi, rlo, rh, h, sx[sx.index("["):], zhi, par, ns, cov))
            sr.append("⟨%d, %d, %d, %s, rec%d hT0⟩" % (zlo, zhi, rlo, rh, k))
    L.append("def urecs : List URec := [%s]\ndef srecs : List SRec := [%s]\n" % (",\n  ".join(ur), ",\n  ".join(sr)))
    L.append("end\n")
    if not test:
        def keys(R, kind):
            return ", ".join("(%d, %d, %d, %s)" % (r[4][0], r[4][1], r[4][2], "none" if r[4][3] is None else "(some %d)" % r[4][3]) for r in R if r[3] == kind)
        L.append("def ukeys : List (Nat × Nat × Nat × Option Nat) := [%s]\ndef skeys : List (Nat × Nat × Nat × Option Nat) := [%s]\n" % (keys(R, "unit"), keys(R, "slab")))
        L.append("theorem ukeys_cov : ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.unit →\n  ∃ k ∈ ukeys, c.zhi = some k.2.1 ∧ k.1 = c.zlo ∧ k.2.2.1 = b.rlo ∧ k.2.2.2 = b.rhi := by decide +kernel\n")
        L.append("theorem skeys_cov : ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.slab → ∀ h, c.zhi = some h →\n  ∃ k ∈ skeys, k.2.1 = h ∧ k.1 = c.zlo ∧ k.2.2.1 = b.rlo ∧ k.2.2.2 = b.rhi := by decide +kernel\n")
        L.append("theorem hunit (hT0 : ∀ L ∈ table, RiffordN6.St (L.1 - 1) L.2) : ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.unit → UnitBox c b :=\n"
                 "  unit_of_recs (urecs hT0) (fun c hc b hb hk => by\n"
                 "    obtain ⟨k, hk1, h1, h2, h3, h4⟩ := ukeys_cov c hc b hb hk\n"
                 "    have hm : k ∈ (urecs hT0).map (fun p => (p.zlo, p.zhi, p.rlo, p.rhi)) := hk1\n"
                 "    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm\n"
                 "    exact ⟨p, hp, h1, h2, h3, h4⟩)\n")
        L.append("theorem hslab (hT0 : ∀ L ∈ table, RiffordN6.St (L.1 - 1) L.2) : ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.slab → ∀ h, c.zhi = some h → SlabStmt ((c.zlo : ℝ) / 28) ((h : ℝ) / 28) (RIn b) :=\n"
                 "  slab_of_recs (srecs hT0) (fun c hc b hb hk h hh => by\n"
                 "    obtain ⟨k, hk1, h1, h2, h3, h4⟩ := skeys_cov c hc b hb hk h hh\n"
                 "    have hm : k ∈ (srecs hT0).map (fun p => (p.zlo, p.zhi, p.rlo, p.rhi)) := hk1\n"
                 "    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm\n"
                 "    exact ⟨p, hp, h1, h2, h3, h4⟩)\n")
    L.append("end Delta5.WorstTime.S7R.Ck\n")
    open(out, "w").write("\n".join(L))

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "ids":
        print(" ".join(TEST if len(sys.argv) > 2 and sys.argv[2] == "TEST" else TABLE)); sys.exit(0)
    if cmd == "gluetsv":   # regenerate the glue from a previously written stmts.tsv (final job)
        R = []
        for l in open(sys.argv[2]):
            f = l.rstrip("\n").split("\t"); k = f[4].split()
            R.append((f[0], f[1], f[2], f[3], (int(k[0]), int(k[1]), int(k[2]), None if k[3] == "None" else int(k[3])), f[5]))
        glue(None, sys.argv[3], len(sys.argv) > 4 and sys.argv[4] == "TEST", R); sys.exit(0)
    root = sys.argv[2]
    if cmd == "tsv":
        for r in rows(root, len(sys.argv) > 3 and sys.argv[3] == "TEST"):
            print("\t".join([r[0], r[1], r[2], r[3], " ".join(str(x) for x in r[4]), r[5]]))
    elif cmd == "glue":
        glue(root, sys.argv[3], len(sys.argv) > 4 and sys.argv[4] == "TEST")
