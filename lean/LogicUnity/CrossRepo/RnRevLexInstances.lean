import LogicUnity.CrossRepo.RnRevLexSplice

/-!
# Instances of the revlex splice theorem

* `blockPat k` (`A_k`): one row-one root `0` reaching every later point and
  `k` adjacent row-two pairs `(2i+1, 2i+2)`. `A2 = blockPat 2` is
  `0 <₁ 1,2,3,4`, `1 <₂ 2`, `3 <₂ 4`.
* `forkPat`: `0 <₁ 1,2,4`, `1 <₂ 2`, `3 <₁ 4`. Its row-one root does not reach
  every later point, and a row-one edge from `0` jumps over the pair into a
  later row-one edge. It satisfies `UnitBlocks`.

All statements are conditional on coverability, which depends on the rows.
-/

namespace LogicUnity.CrossRepo.RnRevLex

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnSerialMinima

/-- `A_k`: a common row-one root over `k` adjacent row-two pairs. -/
def blockPat (k : ℕ) : Pat2 where
  n := 2 * k + 1
  rel e a b := (e = 1 ∧ a.val = 0 ∧ 0 < b.val) ∨ (e = 2 ∧ a.val % 2 = 1 ∧ b.val = a.val + 1)

/-- `A2`. -/
abbrev A2 : Pat2 := blockPat 2

theorem blockPat_unitBlocks (k : ℕ) : UnitBlocks (blockPat k) where
  adjacent := by
    intro i j _ h
    rcases h with ⟨h, -, -⟩ | ⟨-, -, hb⟩
    · exact absurd h (by decide)
    · exact hb
  closed := by
    intro i j _ h u v hu hv
    have hv' : j.val < v.val := hv
    rcases h with ⟨h, -⟩ | ⟨-, hi, hj⟩
    · exact absurd h (by decide)
    · refine ⟨?_, ?_⟩
      · rintro (⟨-, hu0, -⟩ | ⟨h1, -⟩)
        · rcases hu with rfl | rfl <;> omega
        · exact absurd h1 (by decide)
      · rintro (⟨h1, -⟩ | ⟨-, hu1, hv1⟩)
        · exact absurd h1 (by decide)
        · rcases hu with rfl | rfl <;> omega
  trans := by
    intro u i j _ hij h1' _
    have hij' : i.val < j.val := hij
    rcases h1' with ⟨-, hu0, -⟩ | ⟨h, -⟩
    · exact Or.inl ⟨rfl, hu0, by omega⟩
    · exact absurd h (by decide)

theorem blockPat_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (k : ℕ) (hne : ∃ f, Cov rows (blockPat k) f) :
    IsLeast {f | Cov rows (blockPat k) f} (revLexMin rows (blockPat k)) :=
  revLexMin_isLeast hR h1 h2 hne (blockPat_unitBlocks k)

theorem blockPat_isLeastAbove
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (k : ℕ) {a : Ord} (hne : ∃ f, CovAbove rows (blockPat k) a f) :
    IsLeast {f | CovAbove rows (blockPat k) a f} (revLexMinAbove rows (blockPat k) a) :=
  revLexMinAbove_isLeast hR h1 h2 hne (blockPat_unitBlocks k)

theorem A2_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : ∃ f, Cov rows A2 f) :
    IsLeast {f | Cov rows A2 f} (revLexMin rows A2) :=
  blockPat_isLeast hR h1 h2 2 hne

/-- Sanity check of the `A2` relations. -/
theorem A2_rel (e : ℕ) (a b : Fin A2.n) :
    A2.rel e a b ↔ (e = 1 ∧ a.val = 0 ∧ 0 < b.val) ∨
      (e = 2 ∧ ((a.val = 1 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4))) := by
  have ha := a.isLt
  have hb := b.isLt
  change _ ∨ _ ↔ _
  constructor
  · rintro (h | ⟨he, h1, h2⟩)
    · exact Or.inl h
    · refine Or.inr ⟨he, ?_⟩
      change a.val < 2 * 2 + 1 at ha
      omega
  · rintro (h | ⟨he, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨he, ?_⟩
      omega

/-- A diagram whose root does not reach every later point. -/
def forkPat : Pat2 where
  n := 5
  rel e a b :=
    (e = 1 ∧ ((a.val = 0 ∧ (b.val = 1 ∨ b.val = 2 ∨ b.val = 4)) ∨ (a.val = 3 ∧ b.val = 4))) ∨
      (e = 2 ∧ a.val = 1 ∧ b.val = 2)

theorem forkPat_unitBlocks : UnitBlocks forkPat where
  adjacent := by
    intro i j _ h
    rcases h with ⟨h, -⟩ | ⟨-, hi, hj⟩
    · exact absurd h (by decide)
    · omega
  closed := by
    intro i j _ h u v hu hv
    have hv' : j.val < v.val := hv
    rcases h with ⟨h, -⟩ | ⟨-, hi, hj⟩
    · exact absurd h (by decide)
    · refine ⟨?_, ?_⟩
      · rintro (⟨-, hrel⟩ | ⟨h1, -⟩)
        · rcases hu with rfl | rfl <;> omega
        · exact absurd h1 (by decide)
      · rintro (⟨h1, -⟩ | ⟨-, hu1, hv1⟩)
        · exact absurd h1 (by decide)
        · rcases hu with rfl | rfl <;> omega
  trans := by
    intro u i j hui hij h1' h2'
    have hui' : u.val < i.val := hui
    rcases h2' with ⟨h, -⟩ | ⟨-, hi, hj⟩
    · exact absurd h (by decide)
    · rcases h1' with ⟨-, hrel⟩ | ⟨h, -⟩
      · exact Or.inl ⟨rfl, Or.inl ⟨by omega, Or.inr (Or.inl hj)⟩⟩
      · exact absurd h (by decide)

theorem forkPat_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : ∃ f, Cov rows forkPat f) :
    IsLeast {f | Cov rows forkPat f} (revLexMin rows forkPat) :=
  revLexMin_isLeast hR h1 h2 hne forkPat_unitBlocks

end LogicUnity.CrossRepo.RnRevLex

#print axioms LogicUnity.CrossRepo.RnRevLex.blockPat_isLeast
#print axioms LogicUnity.CrossRepo.RnRevLex.blockPat_isLeastAbove
#print axioms LogicUnity.CrossRepo.RnRevLex.A2_isLeast
#print axioms LogicUnity.CrossRepo.RnRevLex.A2_rel
#print axioms LogicUnity.CrossRepo.RnRevLex.forkPat_isLeast
