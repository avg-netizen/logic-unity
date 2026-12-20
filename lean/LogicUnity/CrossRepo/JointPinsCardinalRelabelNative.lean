import LogicUnity.CrossRepo.JointPinsCardinalRelabelOldBound

/-!
# A fully marked completed carrier at the sharp bound for one omission
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

variable {H X F : Set (IterUlt M)} {S : Set ℕ} {c : Cardinal.{u}}
variable {B : EmbeddingAlgebra.{u,0} X} {C : ComposeLaws B} {z : B.A}
variable {a : ℕ → X} {w : Active L ≃ B.A}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)
open Realization (Chart map_word map_axis)
open Expansion Proofs.III25
variable {A : Atlas M H} {U : Atlas.Code A} {g₀ : Ω → Ω}

theorem single_native (d : Ready A) (t : Pointed A g₀) (m : U.Natural)
    (l : ℵ₀ ≤ c) (b : #F ≤ c) (k : c < δ) (n : ℕ) (v : FTotal) :
    Realization.Native g₀ {n} F c := by
  let L := leveled_of_F v
  let T := RealizeClosedShifts.system L
  let o := RealizeClosedShifts.compositions L
  obtain ⟨K,a,q,r⟩ := prepare d m l b
  obtain ⟨f,j,p⟩ := (AnySlot.indices T (gen L) (n:=n) (Full.generator L).zero).frame
    (q.trans_lt k) r.smaller.toSeedHull
  let R := Full.Source.chart j
  let B₁ := Full.algebra j.toSeedHull R T
  let C₁ := Full.composition j.toSeedHull R T o
  have s₀ := Full.Source.pattern T (gen L) j r.smaller
  have y := Expansion.forget s₀ (Set.Subset.refl _)
  have g₁ := Full.laws j.toSeedHull R T (RealizeQiUniversality.laws L)
  have x := Later.track T (gen L) j p
  have i := Full.injective j.toSeedHull R T (fun _ _ e => Subtype.ext e)
  exact ⟨K,hull A (Set.range f),Expansion.algebra y.basis t B₁,
    Expansion.operation y.basis t B₁ C₁,gen L,a,
    Expansion.count l ((le_aleph0_iff_set_countable.mpr d.countable).trans l)
      ((mk_range_le (f:=f)).trans q),
    y.solution r t C₁ d g₁ i,y.tracks t x,
    Realization.expand y.basis t (Realization.source L j.toSeedHull R)⟩

variable (M) in
theorem one_actual :
    ∃ g₀ : Ω → Ω, Realization.Covers M g₀ ∧
      ∀ n (c : Cardinal.{u}), ℵ₀ ≤ c →
        (∀ F : Set I, #F ≤ c → c < δ → (Realization.Native g₀ {n} F c ↔ FTotal)) ∧
        ((∀ F : Set I, #F ≤ c → Realization.Native g₀ {n} F c) ↔ FTotal ∧ c < δ) := by
  obtain ⟨_,_,a,_,d,t,m⟩ := Expansion.ready M
  refine ⟨a,⟨t.strict,t.fixed,Expansion.Ambient.actual d t⟩,fun n c l => ⟨?_,?_,?_⟩⟩
  · exact fun _ b k => ⟨fun y => y.required.1,single_native d t m.natural l b k n⟩
  · intro z
    exact AnySlot.necessary n fun F b => by
      obtain ⟨H,X,B,C,u,q,k,p,w,_⟩ := z F b
      exact ⟨H,X,B,C,u,q,k,p.toPattern,p.laver,w⟩
  exact fun y _ b => single_native d t m.natural l b y.2 n y.1

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.single_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.one_actual
