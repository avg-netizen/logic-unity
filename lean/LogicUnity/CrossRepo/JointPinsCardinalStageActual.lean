import LogicUnity.CrossRepo.JointPinsCardinalStageHigh

/-!
# A single order copy of ambient moving core points

Each point in the copy is the critical point of a full ambient
elementary, signed mover with cofinal orbit. These ambient witnesses
are independent of any particular native action. If a map on a label
set extends to a strict ambient map, the lift of the extension agrees
with the original lift on the entire carrier.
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


def Actual (x : I) : Prop :=
  Core x ∧ CoreI x ∧ ∃ r : I → I, Mover r x ∧ MoverI r x ∧ Elementary r ∧
    (∀ n u w, E n u w ↔ E n (r ∘ u) (r ∘ w)) ∧ ∀ y, ∃ n, y < r^[n] x

namespace Ambient

theorem actual (v : Ready A) (t : Pointed A g) (x : I) : Actual (Full.Thin.trim g x) := by
  obtain ⟨u,w⟩ := cores v t x
  have a := strict_jump x
  exact ⟨u,w,run A a,moves v t a x (low x) (first x),images v t a x (low x) (first x),
    elem v a,rows v a,cofinal t a x (reaches x)⟩

theorem extension (b : Basis X) (a : Map X r) (u : StrictMono h) (e : Set.EqOn h r X)
    (x : hull A X) : run A u x.val = (act A a x).val := by
  obtain ⟨w,m,y,rfl⟩ := present x
  rw [along b]
  exact (at_name A u y m.1).trans (finite A y (fun i _ => e (m.2 i)))

theorem restriction (b : Basis X) (a : Map X r) (t : Pointed A g) (u : StrictMono h) :
    (∀ x : hull A X, run A u x.val = (act A a x).val) ↔ Set.EqOn h r X := by
  refine ⟨fun e x m => ?_,fun e => extension b a u e⟩
  have q := e (mark b t ⟨x,m⟩)
  rw [on_mark b] at q
  exact (Full.Thin.mono t.strict).injective ((at_label t u x).symm.trans q)

theorem points (M : NormalMeasure Ω) :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      ∀ x : IterUlt M, Actual (Full.Thin.trim g x) := by
  obtain ⟨_,_,g,_,v,t,_⟩ := ready M
  exact ⟨g,t.strict,t.fixed,actual v t⟩

end Ambient

theorem realized (M : NormalMeasure Ω) :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : IterUlt M, Actual (Full.Thin.trim g x)) ∧
      ∀ (S : Set ℕ) (c : Cardinal.{u}), ℵ₀ ≤ c →
        (Every (M:=M) S c Full.NativeOn ↔ Every (M:=M) S c (MarkedOn g)) ∧
        (Every (M:=M) S c Full.FaithfulOn ↔ Every (M:=M) S c (MarkedFaithful g)) := by
  obtain ⟨_,_,g,_,v,t,w⟩ := ready M
  refine ⟨g,t.strict,t.fixed,Ambient.actual v t,fun S c l => ?_⟩
  exact ⟨⟨fun h => marked_native v t w.natural l ((native_iff l).mp h),
    fun h F a => (h F a).native⟩,⟨fun h => marked_faithful v t w.natural l
      ((faithful_iff l).mp h),fun h F a => (h F a).native⟩⟩

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Actual
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.actual
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.extension
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.restriction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.points
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.realized
