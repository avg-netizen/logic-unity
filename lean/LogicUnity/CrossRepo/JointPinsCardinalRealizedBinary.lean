import LogicUnity.CrossRepo.JointPinsCardinalRealizedExpand

/-!
# Marked binary models with an exact common arrow chart

Every dyadic slot has its own ambient marked point. No additional
bound is imposed by this stronger realization of the active maps.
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

open Unary
variable (d : Ready A) (t : Pointed A g) (m : U.Natural)
include d t m

theorem binary (l : ℵ₀ ≤ c) (b : #F ≤ c) (k : c < δ)
    (u : ∀ x ∈ F, Double.Short x) (w : Full.Entries M S) : Binary g S F c := by
  obtain ⟨L,e,h⟩ := w
  obtain ⟨D,a,q,v,r⟩ := Shape.collect Shape.doubleStable m l b u
  let j := (Full.generator L).zero
  obtain ⟨f,p⟩ := Shape.doubleCopies (h.place j) (q.trans_lt k) r
  have y := Unary.Chart.display v.toDomain h j p
  have z := Unary.Chart.matched v.toDomain h j p
  let Q := v.toDomain.algebra (Unary.Chart.iso p) (RealizeClosedShifts.system L)
  let T := v.toDomain.composition (Unary.Chart.iso p) (RealizeClosedShifts.system L) (RealizeClosedShifts.compositions L)
  have o := Expansion.laws y.basis t Q
    (v.toDomain.laws (Unary.Chart.iso p) (RealizeClosedShifts.system L) (RealizeQiUniversality.laws L))
  have i := Expansion.inj y.basis t Q (v.toDomain.injective (Unary.Chart.iso p) (RealizeClosedShifts.system L)
    (fun _ _ e => Subtype.ext e))
  exact ⟨hull A D,hull A (f '' D),Expansion.algebra y.basis t Q,
    Expansion.operation y.basis t Q T,gen L,a,
    Expansion.count l ((le_aleph0_iff_set_countable.mpr d.countable).trans l)
      (mk_image_le.trans q),
    (y.model v t d).solution o i,y.toBare.tracks t z,
    expand y.basis t (domain v.toDomain (Unary.Chart.iso p) L)⟩

end Realization

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.binary
