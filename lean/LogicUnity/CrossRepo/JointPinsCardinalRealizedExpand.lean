import LogicUnity.CrossRepo.JointPinsCardinalRealizedMarked

/-!
# Marking the entire slot chart under expansion

Both the arrow type and its two operations are unchanged by
expansion. The position embedding is the existing chart followed
by the same marking used to witness true ambient motion.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "δ" => Order.cof (Set.Iio (s 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy

namespace Realization
variable {L : Leveled}
local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L

variable {H X Y F D : Set (IterUlt M)} {S : Set ℕ} {e : ℕ → IterUlt M}
variable {B : EmbeddingAlgebra.{u,0} X} {C : ComposeLaws B} {z : B.A}
variable {g : Ω → Ω} {c : Cardinal.{u}}

open Expansion
variable {A : Atlas M H} {U : Atlas.Code A}

theorem expand (b : Expansion.Basis X) (t : Pointed A g)
    {p : ℕ → X} {w : Active L ≃ B.A} (m : Chart L B C z p w) :
    Marked g (Expansion.algebra b t B) (Expansion.operation b t B C) z := by
  refine ⟨L,Expansion.mark b t ∘ p,w,⟨(mark_mono b t).comp m.strict,
    m.root,m.app,m.comp,?_,?_⟩,fun i => ⟨(p i).val,rfl⟩⟩
  · exact fun a => congrArg (Expansion.mark b t) (m.crit a)
  intro a i
  exact (congrArg (Expansion.mark b t) (m.act a i)).trans
    (Expansion.evaluation b t B _ _).symm

theorem domain (b : Unary.Domain D) (l : D ≃o X) (L : Leveled) :
    Chart L (b.algebra l S₀) (b.composition l S₀ C₀) (gen L)
      (b.index l) (Equiv.refl (Active L)) :=
  ⟨b.index_mono l,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
    fun a i => (b.point l a.prop.1.mono i).symm⟩

end Realization

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.expand
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.domain
