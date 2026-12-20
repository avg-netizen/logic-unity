import LogicUnity.CrossRepo.JointPinsCardinalGapUnroll

/-!
# Sharp simultaneous threshold for expanded copies

One binary relation detects the obstruction for every layout with
a given gap. Below this threshold one hull handles every layout
whose first gap occurs no earlier, for any prescribed collection
of finitary predicates of the same size.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

namespace Wide
open Direct Full.Thin
open JointPinsRoom.Blocks (floor col)
variable {n i j : ℕ} {ι : Type u} {c : Cardinal.{u}} {A : Set (Set Ω)}

variable {y : ℕ → IterUlt M} {r : ℕ → ℕ}

variable {R : ι → Extra Ω} {e : ℕ → IterUlt M} {f : IterUlt M → IterUlt M}

variable {g : H → IterUlt M}


theorem skip (n : ℕ) : Layout n (skipAt (n+1)) ∧
    skipAt (n+1) n + 1 < skipAt (n+1) (n+1) := by
  refine ⟨⟨⟨skipAt_mono _,by simp [skipAt]⟩,?_⟩,by simp [skipAt]⟩
  intro j l
  simp [skipAt,l,Nat.lt_succ_of_lt l]

def Available (M : NormalMeasure Ω) {ι : Type u} (R : ι → Extra Ω) (n : ℕ)
    (c : Cardinal.{u}) := ∀ F : Set (IterUlt M), #F ≤ c →
  ∃ H : Set (IterUlt M), F ⊆ H ∧ #H ≤ c ∧ PairSlots.Reflect H ∧
    ∃ A y, Row M n A y ∧ ∀ p, Layout n p → ∃ g : H → IterUlt M, Copy R p (seat n y p) H g

theorem available (R : ι → Extra Ω) (l : ℵ₀ ≤ c) (b : c < gapSize M n)
    (d : #ι < gapSize M n) : Available M R n c := by
  intro T a
  obtain ⟨Y,m,u,v⟩ := PairSlots.reflect_hull l a
  exact ⟨Y,m,u,v,simultaneous R v.toSeedHull (u.trans_lt b) d⟩

theorem impossible (C : Coding Ω) (M : NormalMeasure Ω) (n : ℕ) :
    ∃ F : Set (IterUlt M), #F = gapSize M n ∧ PairSlots.Reflect F ∧
      ∀ p : ℕ → ℕ, p n+1 < p (n+1) → ∀ H : Set (IterUlt M), F ⊆ H →
        ∀ g : H → IterUlt M, Full.Frame p H g → ¬ Keeps C.one g := by
  haveI := infinite_base M
  have l := (aleph0_le_mk Ω).trans ((selector_bounds M).1.le.trans (gap_bounds M n).1)
  obtain ⟨T,e,r⟩ := (C.first M n).1
  obtain ⟨Y,m,u,v⟩ := PairSlots.reflect_hull l e.le
  refine ⟨Y,le_antisymm u (e.symm.trans_le (mk_le_mk_of_subset m)),v,
    fun p a H w g t d => ?_⟩
  obtain ⟨f,b,j,h⟩ := forced v w t d a
  exact r ⟨f,b.restrict m,j,fun i x z => h i x fun k q => m (z k q)⟩

theorem sharp (C : Coding Ω) (M : NormalMeasure Ω) (n : ℕ) (l : ℵ₀ ≤ c) :
    Available M C.one n c ↔ c < gapSize M n := by
  refine ⟨fun a => lt_of_not_ge fun d => ?_,fun b => available _ l b (small_one M n)⟩
  obtain ⟨T,e,_,r⟩ := impossible C M n
  obtain ⟨H,w,_,_,_,_,_,t⟩ := a T (e.trans_le d)
  obtain ⟨g,k⟩ := t _ (skip n).1
  exact r _ (skip n).2 H w g k.toFrame k.keeps

theorem all (M : NormalMeasure Ω) (n : ℕ) (l : ℵ₀ ≤ c) :
    (∀ ι : Type u, ∀ R : ι → Extra Ω, #ι ≤ c → Available M R n c) ↔ c < gapSize M n := by
  refine ⟨fun v => ?_,fun b _ R d => available R l b (d.trans_lt b)⟩
  obtain ⟨C⟩ := coding (M:=M)
  exact (sharp C M n l).mp (v _ C.one (mk_le_aleph0.trans l))

theorem lower (M : NormalMeasure Ω) (n : ℕ) : gapSize M n ≤ cost M n := by
  obtain ⟨F,e,_,r⟩ := obstruction M n
  by_contra! u
  obtain ⟨C⟩ := coding (M:=M)
  obtain ⟨H,w,_,_,_,_,_,t⟩ := available C.one ((large M 0).le.trans (costs M n).1)
    u (small_one M n) F e.le
  obtain ⟨g,k⟩ := t _ (skip n).1
  exact r _ (skip n).2 H w g k.toFrame

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.skip
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.available
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.impossible
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.sharp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.lower
