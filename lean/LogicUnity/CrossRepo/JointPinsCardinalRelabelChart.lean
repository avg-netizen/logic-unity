import LogicUnity.CrossRepo.JointPinsCardinalRelabelTotal

/-!
# Application graph in every completed chart

These comparisons use only the slot chart. They apply also
where just a finite collection of old omissions is prescribed
globally, and to relabelings with infinitely many gaps.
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

local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L
local notation "κ₀" => kappa S₀ (gen L)
open Realization (Chart map_word map_axis)
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable {B : EmbeddingAlgebra.{u,v} X} {C : ComposeLaws B} {z : B.A}
variable {a : ℕ → X} {w : Active L ≃ B.A}
local notation "κ" => kappa B z

open RealizeDyadicApplication (query)
variable (t₀ : Chart L B C z a w)
variable (h : StrictMono f) (u : f ≠ id) (k : StrictMono g) (v : g ≠ id)
local notation "D" => B.app (w (arrow L h u)) (w (arrow L k v))

include t₀

theorem action_injective : Function.Injective B.act := by
  intro b c e
  obtain ⟨s,rfl⟩ := w.surjective b
  obtain ⟨t,rfl⟩ := w.surjective c
  exact congrArg w (Subtype.ext (funext fun i => t₀.strict.injective
    ((t₀.act s i).trans ((congrFun e _).trans (t₀.act t i).symm))))

theorem point (i : ℕ) :
    B.act (w (arrow L h u)) (κ i) = κ (f i) := by
  rw [←map_axis t₀,←map_axis t₀,←t₀.act]
  exact congrArg a (acts L h i)

theorem product_axis (i : ℕ) :
    B.act D (κ i) = a (query (onSlots L h) (onSlots L k) (κ₀ i)) := by
  rw [←t₀.app,←map_axis t₀,←t₀.act]
  rfl

theorem product_graph (d : ∀ i < n, g i = i) (m : n < g n) (i j : ℕ) :
    B.act D (κ i) = κ j ↔ (i < f n ∧ j = i) ∨ ∃ s, f s = i ∧ f (g s) = j := by
  rw [product_axis t₀ h u k v,←map_axis t₀,t₀.strict.injective.eq_iff]
  exact graph L h k d m _ _

theorem product_hits (d : ∀ i < n, g i = i) (m : n < g n) (i : ℕ) :
    B.act D (κ i) ∈ Set.range (κ) ↔ i < f n ∨ i ∈ Set.range f := by
  constructor
  · rintro ⟨j,e⟩
    rcases (product_graph t₀ h u k v d m _ _).mp e.symm with ⟨l,_⟩|⟨s,p,_⟩
    · exact .inl l
    exact .inr ⟨s,p⟩
  rintro (b|⟨s,e⟩)
  · exact ⟨i,((product_graph t₀ h u k v d m _ _).mpr (.inl ⟨b,rfl⟩)).symm⟩
  exact ⟨f (g s),((product_graph t₀ h u k v d m _ _).mpr (.inr ⟨s,e,rfl⟩)).symm⟩

theorem preserves_iff (d : ∀ i < n, g i = i) (m : n < g n) :
    (∀ i, B.act D (κ i) ∈ Set.range (κ)) ↔ Reindex.Tail f n := by
  rw [←(criterion L h k d m).2,Preserves]
  exact forall_congr' fun i => exists_congr fun j => by
    rw [eq_comm,product_graph t₀ h u k v d m,graph L h k d m]

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.action_injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.product_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.product_graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.product_hits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.preserves_iff
