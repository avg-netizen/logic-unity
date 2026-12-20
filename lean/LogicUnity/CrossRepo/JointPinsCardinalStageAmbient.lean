import LogicUnity.CrossRepo.JointPinsCardinalStageCriterion

/-!
# The action on the entire ambient limit

With all labels allowed, every point has a name. The resulting
representation of strict order embeddings is faithful and retains
each of the original shifts literally.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)


variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

open RealizePair (LocallyFinite)

variable {S : Set ℕ}
open RealizeRestriction (TotalMap peel eventual_id)

variable {B : EmbeddingAlgebra.{u,v} X} {z : B.A}

namespace Ambient
local notation "All" => (Set.univ : Set I)
local notation "Whole" => hull A All


theorem has (A : Atlas M H) (x : I) : x ∈ hull A All := by
  obtain ⟨y,w,u,e⟩ := A.represent x
  exact ⟨w,⟨u,fun _ => trivial⟩,y,e⟩

theorem base (M : NormalMeasure Ω) : Basis (Set.univ : Set (IterUlt M)) := fun _ => trivial

theorem total (a : StrictMono r) : Map All r := ⟨a.strictMonoOn _,fun _ _ => trivial⟩

noncomputable def iso (A : Atlas M H) : hull A All ≃o I :=
  StrictMono.orderIsoOfSurjective (Subtype.val : hull A All → I) (fun _ _ e => e)
    (fun x => ⟨⟨x,has A x⟩,rfl⟩)

noncomputable def run (A : Atlas M H) (a : StrictMono r) (x : I) : I :=
  (act A (total a) ⟨x,has A x⟩).val

theorem at_name (A : Atlas M H) (a : StrictMono r) (x : H) (m : StrictMono w) :
    run A a (A.build x w) = A.build x (r ∘ w) :=
  congrArg Subtype.val (along (A:=A) (base M) (total a)
    (show Good All w from ⟨m,fun _ => trivial⟩) x)

theorem at_label (t : Pointed A g) (a : StrictMono r) (x : I) :
    run A a (Full.Thin.trim g x) = Full.Thin.trim g (r x) :=
  congrArg Subtype.val (on_mark (base M) (total a) t ⟨x,trivial⟩)

theorem composition (A : Atlas M H) (a : StrictMono r) (b : StrictMono h) :
    run A (a.comp b) = run A a ∘ run A b := by
  funext x
  obtain ⟨y,w,m,rfl⟩ := A.represent x
  rw [Function.comp_apply,at_name _ _ y m,at_name _ _ y m,at_name _ _ y (b.comp m)]
  rfl

theorem shifts (A : Atlas M H) (a : StrictMono p) :
    run A (shift_strictMono M _ a) = shift M _ a := by
  funext x
  obtain ⟨y,w,m,rfl⟩ := A.represent x
  rw [at_name _ _ y m,A.shift_build]

theorem identity (A : Atlas M H) :
    run A (strictMono_id : StrictMono (id : I → I)) = id := by
  funext x
  obtain ⟨y,w,m,rfl⟩ := A.represent x
  rw [at_name _ _ y m]; rfl

theorem faithful (t : Pointed A g) (a : StrictMono r) (b : StrictMono h) :
    run A a = run A b ↔ r = h := by
  refine ⟨fun l => ?_,by rintro rfl; rfl⟩
  exact funext fun x => (Full.Thin.mono t.strict).injective
    ((at_label t a x).symm.trans ((congrFun l _).trans (at_label t b x)))

theorem support (A : Atlas M H) (x : I) :
    ∃ F : Finset I, ∀ (r h : I → I) (a : StrictMono r) (b : StrictMono h),
      run A a x = run A b x ↔ ∀ y ∈ F, r y = h y := by
  classical
  obtain ⟨y,w,m,rfl⟩ := A.represent x
  refine ⟨(slots y.val).image w,fun r h a b => ?_⟩
  rw [at_name _ _ y m,at_name _ _ y m,Expansion.compare _ _ (a.comp m) (b.comp m)]
  simp only [Function.comp_apply,Finset.forall_mem_image]

end Ambient
end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.has
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.iso
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.run
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.at_name
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.at_label
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.composition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.shifts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.identity
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.support
