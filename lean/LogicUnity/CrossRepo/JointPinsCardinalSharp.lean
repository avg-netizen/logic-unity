import LogicUnity.CrossRepo.JointPinsCardinalBinary

/-!
# The exact threshold for finitary expansions

The binary coding relation does not depend on the number of free
coordinates, the tested set or the normal measure once a coding of
the base has been fixed. Failure occurs on a subset of the range of
the old shift with only the missing seed added.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Direct
variable {F : Set (IterUlt M)} {n : ℕ} {c : Cardinal.{u}}

theorem small_one (M : NormalMeasure Ω) (n : ℕ) : #(PUnit.{u+1}) < gapSize M n := by
  haveI := infinite_base M
  exact (mk_le_aleph0.trans (aleph0_le_mk Ω)).trans_lt
    ((selector_bounds M).1.trans_le (gap_bounds M n).1)

theorem unexpanded (w : Signed F)
    {R : Ω → Ω → Prop} (v : ∀ f, DiagramOn F f → ∀ x ∈ F, ∀ y ∈ F,
      Related R x y ↔ Related R (f x) (f y)) :
    Expanded 2 (fun _ : PUnit.{u+1} => binary R) F := by
  obtain ⟨f,d,t⟩ := w
  refine ⟨f,d,fun z => (t z).trans (two M z).symm,fun _ x h => ?_⟩
  exact v f d _ (h 0 (show 0 < 2 by decide)) _ (h 1 (show 1 < 2 by decide))

namespace Coding
variable (C : Coding Ω)

theorem witness (M : NormalMeasure Ω) (n : ℕ) :
    ∃ A : Set (Set Ω), #A = gapSize M n ∧ (∀ T ∈ A, T ∈ M.U) ∧
      #(C.scene M A) = gapSize M n ∧ ¬ Expanded n C.one (C.scene M A) := by
  haveI := infinite_base M
  obtain ⟨A,e,u,t⟩ := (gap_least M n).1
  have w : ¬ Expanded n C.one (C.scene M A) := fun v => t (C.necessary v u)
  have b : ℵ₀ ≤ #A := (aleph0_le_mk Ω).trans
    ((selector_bounds M).1.le.trans ((gap_bounds M n).1.trans_eq e.symm))
  exact ⟨A,e,u,le_antisymm ((C.size M b).trans_eq e)
    (le_of_not_gt fun k => w (expanded C.one k (small_one M n))),w⟩

theorem first (M : NormalMeasure Ω) (n : ℕ) :
    IsLeast {c | ∃ F : Set (IterUlt M), #F = c ∧ ¬ Expanded n C.one F} (gapSize M n) := by
  obtain ⟨A,_,_,e,t⟩ := C.witness M n
  refine ⟨⟨_,e,t⟩,?_⟩
  rintro _ ⟨F,rfl,h⟩
  exact le_of_not_gt fun b => h (expanded C.one b (small_one M n))

theorem restricted (M : NormalMeasure Ω) (n : ℕ) :
    IsLeast {c | ∃ F : Set (IterUlt M), F ⊆ insert (seed 1) (Set.range (kShift M)) ∧
      #F = c ∧ ¬ Expanded n C.one F} (gapSize M n) := by
  obtain ⟨A,_,_,e,t⟩ := C.witness M n
  refine ⟨⟨_,C.shape M A,e,t⟩,?_⟩
  rintro _ ⟨F,_,rfl,h⟩
  exact (C.first M n).2 ⟨F,rfl,h⟩

theorem sharp :
    c < gapSize M n ↔ ∀ F : Set I, #F ≤ c → Expanded n C.one F := by
  refine ⟨fun b F t => expanded C.one (t.trans_lt b) (small_one M n),fun v => ?_⟩
  obtain ⟨F,d,h⟩ := (C.first M n).1
  exact lt_of_not_ge fun q => h (v F (d.trans_le q))

theorem separation (h : gapSize M 2 < threshold M) :
    ∃ F : Set I, #F = gapSize M 2 ∧ F ⊆ insert (s 1) (Set.range (kShift M)) ∧
      Signed F ∧ ¬ Expanded 2 C.one F := by
  obtain ⟨F,t,d,n⟩ := (C.restricted M 2).1
  refine ⟨F,d,t,?_,n⟩
  by_contra w
  exact h.not_ge ((signed_exact M).2 ⟨F,d,w⟩)

theorem equality_of_invariant
    (h : ∀ (F : Set I) (f : I → I), DiagramOn F f → ∀ x ∈ F, ∀ y ∈ F,
      Related C.rel x y ↔ Related C.rel (f x) (f y)) :
    threshold M = gapSize M 2 := by
  refine le_antisymm (le_of_not_gt fun l => ?_) (gap_le_threshold M)
  obtain ⟨F,_,_,d,n⟩ := C.separation l
  exact n (unexpanded d (h F))

end Coding

theorem all_languages (l : 1 ≤ c) :
    c < gapSize M n ↔ ∀ (ι : Type u) (R : ι → Extra Ω), #ι ≤ c →
      ∀ F : Set I, #F ≤ c → Expanded n R F := by
  refine ⟨fun b _ R t _ h => expanded R (h.trans_lt b) (t.trans_lt b),fun v => ?_⟩
  obtain ⟨C⟩ := coding (M:=M)
  exact C.sharp.mpr (v _ _ (by simpa using l))

theorem maximum (M : NormalMeasure Ω) (b : Order.cof (Set.Iio (seed (M:=M) 1)) ≤ gapSize M 2) :
    threshold M = Order.cof (Set.Iio (seed (M:=M) 1)) :=
  le_antisymm (threshold_bounds M).2 (b.trans (gap_le_threshold M))

end Direct

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.witness
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.restricted
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.sharp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.separation
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.Coding.equality_of_invariant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.all_languages
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Direct.maximum
