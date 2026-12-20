import LogicUnity.CrossRepo.JointPinsCardinalFamilies

/-!
# The signed size at every level

An obstruction may be counted by its points or by its finite pieces.
Both conventions give exactly the same threshold. The hierarchy
lies between the unrestricted predicate and the single-omission
hierarchies.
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
open Traces.Layer (On number)

variable {n : ℕ} {F : Set (IterUlt M)} {A : Set (Finset (IterUlt M))}

def pieces (F : Set I) := {B : Finset I | (B : Set I) ⊆ F}

theorem pieces_iff : Fits n (pieces F) ↔ Traces.Layer.On n F := by
  constructor
  · rintro ⟨f,q,v⟩
    exact ⟨f,from_finite v,q⟩
  rintro ⟨f,d,q⟩
  exact ⟨f,q,fun B m => d.restrict m⟩

theorem pieces_bound {c : Cardinal.{u}} (b : ℵ₀ ≤ c) (l : #F ≤ c) : #(pieces F) ≤ c := by
  classical
  have t : pieces F ⊆ Set.range (fun B : Finset F => B.image (Subtype.val : F → I)) := by
    intro X m
    let Y := X.attach.image (fun x => (⟨x.val,m x.property⟩ : F))
    refine ⟨Y,?_⟩
    ext p
    constructor
    · intro w
      obtain ⟨x,g,rfl⟩ := Finset.mem_image.mp w
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp g
      exact x.property
    intro w
    exact Finset.mem_image.mpr ⟨⟨p,m w⟩,Finset.mem_image.mpr
      ⟨⟨p,w⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩
  refine (mk_le_mk_of_subset t).trans (mk_range_le.trans ?_)
  rcases finite_or_infinite F with h|h
  · exact (lt_aleph0_of_finite _).le.trans b
  exact (mk_finset_of_infinite _).trans_le l

theorem fails_on {c : Cardinal.{u}} (b : ℵ₀ ≤ c) (v : #A ≤ c) (r : ¬ Fits n A) :
    ∃ F : Set I, #F ≤ c ∧ ¬ Traces.Layer.On n F := by
  let F := ⋃ B : A, (B.val : Set I)
  refine ⟨F,(mk_iUnion_le _).trans (mul_le_of_le b v (ciSup_le' ?_)),?_⟩
  · exact fun i => (lt_aleph0_of_finite i.val).le.trans b
  rintro ⟨f,d,q⟩
  exact r ⟨f,q,fun B m => d.restrict (Set.subset_iUnion
    (fun T : A => (T.val : Set I)) ⟨B,m⟩)⟩

def failures (M : NormalMeasure Ω) (n : ℕ) : Set Cardinal.{u} :=
  {c | ∃ F : Set (IterUlt M), #F = c ∧ ¬ Traces.Layer.On n F}

noncomputable def size (M : NormalMeasure Ω) (n : ℕ) := sInf (failures M n)

theorem least (M : NormalMeasure Ω) (n : ℕ) : IsLeast (failures M n) (size M n) := by
  obtain ⟨F,_,t,e⟩ := (Traces.Layer.first M n).1
  exact ⟨csInf_mem ⟨_,F,e,t⟩,fun _ h => csInf_le' h⟩

theorem sandwich (M : NormalMeasure Ω) (n : ℕ) :
    gapSize M n ≤ size M n ∧ size M n ≤ number M n := by
  obtain ⟨F,_,t,e⟩ := (Traces.Layer.first M n).1
  refine ⟨le_of_not_gt fun h => ?_,(least M n).2 ⟨F,e,t⟩⟩
  obtain ⟨A,b,w⟩ := (least M n).1
  obtain ⟨C⟩ := Direct.coding (M:=M)
  obtain ⟨f,d,g,_⟩ := Direct.expanded C.one (b.trans_lt h) (Direct.small_one M n)
  exact w ⟨f,d,g⟩

theorem large (M : NormalMeasure Ω) (n : ℕ) : ℵ₀ < size M n := by
  haveI := infinite_base M
  exact (aleph0_le_mk Ω).trans_lt (((selector_bounds M).1.trans_le
    (gap_bounds M n).1).trans_le (sandwich M n).1)

theorem original (M : NormalMeasure Ω) : size M 2 = threshold M := by
  apply (least M 2).unique
  simpa only [failures,Traces.Layer.on_two,SignedFailure,Signed] using signed_exact M

end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.pieces_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.fails_on
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.least
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.sandwich
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.original
