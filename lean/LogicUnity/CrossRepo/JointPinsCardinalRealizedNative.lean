import LogicUnity.CrossRepo.JointPinsCardinalRealizedBinary

/-!
# Realizing the entire chart in the original signed language

First retain the arrow and position coordinates in the native
copy. Expanding the prepared input then places every slot on
the fixed ambient copy, with no change in the cardinal bound.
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

variable (L) in
theorem source (b : SeedHull D) (l : D ≃o X) :
    Chart L (Full.algebra b l S₀) (Full.composition b l S₀ C₀) (gen L)
      (Full.point b l) (Equiv.refl (Active L)) :=
  ⟨Full.point_mono b l,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
    fun a i => (Full.at_point b l a.prop.1.mono i).symm⟩

variable (d : Ready A) (t : Pointed A g) (m : U.Natural)
include d t m

theorem native (l : ℵ₀ ≤ c) (b : #F ≤ c) (k : c < selectorSize M)
    (w : Full.Entries M S) : Native g S F c := by
  obtain ⟨L,e,h⟩ := w
  obtain ⟨K,a,q,r⟩ := prepare d m l b
  obtain ⟨D,f,p,u,v,j⟩ := CardinalGap.Native.tracked l q k h (Full.generator L).zero
  let T := RealizeClosedShifts.system L
  let o := RealizeClosedShifts.compositions L
  let R := Full.Source.chart j.toFrame
  let B₁ := Full.algebra j.toSeedHull R T
  let C₁ := Full.composition j.toSeedHull R T o
  have s₀ := Full.Source.pattern T (gen L) j.toFrame v
  have y := Expansion.forget s₀ p
  have g₀ := Full.laws j.toSeedHull R T (RealizeQiUniversality.laws L)
  have x := (Full.tracked_iff T (gen L) j S).mpr h
  have i := Full.injective j.toSeedHull R T (fun _ _ e => Subtype.ext e)
  exact ⟨K,hull A (Set.range f),Expansion.algebra y.basis t B₁,
    Expansion.operation y.basis t B₁ C₁,gen L,a,
    Expansion.count l ((le_aleph0_iff_set_countable.mpr d.countable).trans l) u,
    y.solution r t C₁ d g₀ i,y.tracks t x,
    expand y.basis t (source L j.toSeedHull R)⟩

end Realization

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.source
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.native
