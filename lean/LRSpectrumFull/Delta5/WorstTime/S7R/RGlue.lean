module

public import LRSpectrumFull.Delta5.WorstTime.S7R.RRootS
public import LRSpectrumFull.Delta5.WorstTime.S7R.RAsmCover

/-!
# S7R glue: the 49 statements as records, `HUnit` and `HSlab` from their coverage

`URec`/`SRec` pair the numeric key of a table band (`zlo`, `zhi`, `rlo`, `rhi`) with the proved statement.
`unit_of_recs`/`slab_of_recs`: if every unit (slab) band of `cols` has a record with the same key (checked by
`decide`), then `HUnit`/`HSlab` (bodies identical to `S7.Compose.HUnit/HSlab`) hold.
-/

@[expose] public section

open CoveringAtInfinity Set

namespace Delta5.WorstTime.S7R.Ck

open Delta5.WorstTime.S7 (Col Band Kind ZIn RIn SlabStmt cols)

/-- `TabOK` for every statement, from the single hypothesis about the list table. -/
theorem tabOK_of (hT0 : ∀ L ∈ table, RiffordN6.St (L.1 - 1) L.2) (S : Stmt) : TabOK S :=
  fun L hL _ => hT0 L hL

structure URec where
  zlo : Nat
  zhi : Nat
  rlo : Nat
  rhi : Option Nat
  ok : UnitBox ⟨zlo, some zhi, []⟩ ⟨rlo, rhi, Kind.unit⟩

structure SRec where
  zlo : Nat
  zhi : Nat
  rlo : Nat
  rhi : Option Nat
  ok : SlabStmt ((zlo : ℝ) / 28) ((zhi : ℝ) / 28) (RIn ⟨rlo, rhi, Kind.slab⟩)

theorem unit_of_recs (l : List URec)
    (hcov : ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.unit →
      ∃ p ∈ l, c.zhi = some p.zhi ∧ p.zlo = c.zlo ∧ p.rlo = b.rlo ∧ p.rhi = b.rhi) :
    ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.unit → UnitBox c b := by
  intro c hc b hb hk
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := hcov c hc b hb hk
  have := p.ok
  intro z hz hZ hR
  apply this z hz
  · rw [h2] at *; exact ⟨hZ.1, fun h hh => by simp at hh; subst hh; exact hZ.2 p.zhi h1⟩
  · exact ⟨by rw [h3]; exact hR.1, fun k hk' => by rw [h4] at hk'; exact hR.2 k hk'⟩

theorem slab_of_recs (l : List SRec)
    (hcov : ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.slab → ∀ h, c.zhi = some h →
      ∃ p ∈ l, p.zhi = h ∧ p.zlo = c.zlo ∧ p.rlo = b.rlo ∧ p.rhi = b.rhi) :
    ∀ c ∈ cols, ∀ b ∈ c.bands, b.kind = Kind.slab → ∀ h, c.zhi = some h →
      SlabStmt ((c.zlo : ℝ) / 28) ((h : ℝ) / 28) (RIn b) := by
  intro c hc b hb hk h hh
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := hcov c hc b hb hk h hh
  have := p.ok
  rw [h1, h2] at this
  intro w hw hw1 hR
  apply this w hw hw1
  exact ⟨by rw [h3]; exact hR.1, fun k hk' => by rw [h4] at hk'; exact hR.2 k hk'⟩

end Delta5.WorstTime.S7R.Ck
