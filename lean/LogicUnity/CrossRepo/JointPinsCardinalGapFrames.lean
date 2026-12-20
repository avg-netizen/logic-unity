import LogicUnity.CrossRepo.JointPinsCardinalGapNecessary

/-!
# Exact reach of the full frame construction

The first gap controls the threshold for any strictly increasing
layout fixing zero. One hull simultaneously carries every permitted
frame and the frames agree on all the common initial segments.
For the paired layout the first gap follows index two.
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

variable {c : Cardinal.{u}} {i : ℕ}

theorem frames (v : SeedHull H) :
    ∃ f : (ℕ → ℕ) → H → I,
      (∀ p, Allowed M (#H) p → Full.Frame p H (f p)) ∧
      ∀ p q, Allowed M (#H) p → Allowed M (#H) q → ∀ i,
        (∀ j ≤ i, p j = q j) → ∀ x : H, x.val < s (p i+1) → f p x = f q x := by
  obtain ⟨R,d⟩ := coherent H
  refine ⟨fun p => R p ∘ Subtype.val,fun p h => ?_,
    fun p q b e j w x l => d.agree p q b e j w _ x.property l⟩
  have t := d.diagram p h
  refine ⟨v,⟨h.1,h.2.1⟩,?_,?_,fun x => d.inverse p h x.val⟩
  · intro φ x
    exact (t.formulas _ _ (fun i _ => (x i).property)).symm.trans (v.incl φ x)
  intro n x y
  exact (v.rows n x y).trans (t.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))

def Universal (M : NormalMeasure Ω) (p : ℕ → ℕ) (c : Cardinal.{u}) :=
  ∀ F : Set (IterUlt M), #F ≤ c → ∃ H : Set (IterUlt M),
    F ⊆ H ∧ #H ≤ c ∧ ∃ f : H → IterUlt M, Full.Frame p H f

theorem universal (M : NormalMeasure Ω) (p : ℕ → ℕ) (l : ℵ₀ ≤ c) :
    Universal M p c ↔ Allowed M c p := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,w⟩ := h ∅ (by simp)
    refine ⟨w.blocks.mono,w.blocks.zero,fun j g => ?_⟩
    obtain ⟨T,e,_,r⟩ := obstruction M j
    by_contra! t
    obtain ⟨Y,m,_,f,d⟩ := h T (e.trans_le t)
    exact r _ g Y m f d
  intro h T b
  obtain ⟨Y,m,t,v⟩ := PairSlots.reflect_hull l b
  obtain ⟨R,d,_⟩ := frames v.toSeedHull
  exact ⟨Y,m,t,_,d p (h.mono t)⟩

def First (p : ℕ → ℕ) (i : ℕ) :=
  p i + 1 < p (i+1) ∧ ∀ j < i, p (j+1) = p j+1

theorem test (h : StrictMono p) (z : p 0 = 0) (u : First p i) :
    Allowed M c p ↔ c < cost M i := by
  refine ⟨fun v => v.2.2 _ u.1,fun b => ⟨h,z,fun j g => ?_⟩⟩
  have e : i ≤ j := le_of_not_gt fun r => g.ne (u.2 j r).symm
  exact b.trans_le (increasing M e)

theorem first_gap (M : NormalMeasure Ω) (l : ℵ₀ ≤ c) (h : StrictMono p)
    (z : p 0 = 0) (u : First p i) :
    Universal M p c ↔ c < cost M i :=
  (universal M p l).trans (test h z u)

theorem first_failure (M : NormalMeasure Ω) (h : StrictMono p)
    (z : p 0 = 0) (u : First p i) :
    IsLeast {d | ∃ F : Set (IterUlt M), #F = d ∧ ∀ H : Set (IterUlt M),
      F ⊆ H → ∀ f : H → IterUlt M, ¬ Full.Frame p H f} (cost M i) := by
  obtain ⟨T,e,_,r⟩ := obstruction M i
  refine ⟨⟨T,e,r p u.1⟩,?_⟩
  rintro _ ⟨A,rfl,t⟩
  by_contra! g
  have q := max_lt ((large M 0).trans_le (costs M i).1) g
  obtain ⟨B,l,_,f,v⟩ := (first_gap M (le_max_left _ _) h z u).mpr q A (le_max_right _ _)
  exact t B l f v

theorem paired (M : NormalMeasure Ω) (l : ℵ₀ ≤ c) :
    Universal M PairSlots.P c ↔ c < cost M 2 := by
  apply first_gap M l PairSlots.inc PairSlots.blocks.zero
  refine ⟨by decide,?_⟩
  intro j h
  interval_cases j <;> decide

theorem paired_bounds (M : NormalMeasure Ω) :
    selectorSize M ≤ cost M 2 ∧ cost M 2 ≤ threshold M :=
  ⟨(gap_zero M).symm.trans_le ((sandwich M 0).1.trans (costs M 2).1),
    (costs M 2).2.trans_eq (original M)⟩

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.frames
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.universal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.first_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.first_failure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.paired
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.paired_bounds
