import LogicUnity.CrossRepo.JointPinsCardinalRealizedChart

/-!
# From any completed chart to the literal rank algebra

The image consists exactly of those strong moving maps whose
low membership tables at every level are realized by words.
There is no choice of approximating sequence in the statement.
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

variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {B : EmbeddingAlgebra.{u,v} X}
variable {C : ComposeLaws B} {z : B.A} {p : ℕ → X} {w₀ : Active L ≃ B.A}

open Rank.Completion
variable {o : Ordinal.{w}} {ho : Order.IsSuccPrelimit o}
local notation "A₁" => universeAlgebra ho
local notation "C₁" => universeComp ho
variable (u : (universeAlgebra ho).A)
local notation "P₁" => Rank.position u.val u.prop

theorem rank_image (L : Leveled) (b : (A₁).A) :
    b ∈ Set.range (arrow u (L:=L)) ↔ LocalRows u b.val.val := by
  rw [recognize u L b.prop]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,a.prop.1,rfl⟩
  rintro ⟨f,t,r⟩
  have k : f ≠ id := by
    intro e
    subst f
    have h : b.val.val = id := r.symm.trans (Rank.Completion.identity u L)
    obtain ⟨i,m⟩ := b.val.prop.2
    exact m (congrFun h _)
  exact ⟨⟨f,t,k⟩,Subtype.ext (Subtype.ext r)⟩

variable (t : Chart L B C z p w₀)
include t

theorem realize :
    ∃ j : B.A → (A₁).A, Function.Injective j ∧ j z = u ∧
      (∀ a b, j (B.app a b) = (A₁).app (j a) (j b)) ∧
      (∀ a b, j (C.comp a b) = (C₁).comp (j a) (j b)) ∧
      (∀ a, ∃ n, B.crit a = p n ∧ (A₁).crit (j a) = P₁ n) ∧
      (∀ a i, ∃ n, B.act a (p i) = p n ∧ (A₁).act (j a) (P₁ i) = P₁ n) ∧
      (∀ b, b ∈ Set.range j ↔ LocalRows u b.val.val) := by
  let j := arrow u ∘ w₀.symm
  have e (a) : j (w₀ a) = arrow u a := congrArg (arrow u) (w₀.symm_apply_apply a)
  refine ⟨j,(arrow_injective u).comp w₀.symm.injective,?_,?_,?_,?_,?_,?_⟩
  · rw [← t.root,e]
    exact Rank.Completion.generator u L
  · intro a b
    obtain ⟨a,rfl⟩ := w₀.surjective a
    obtain ⟨b,rfl⟩ := w₀.surjective b
    rw [←t.app,e,e,e]
    exact application u a b
  · intro a b
    obtain ⟨a,rfl⟩ := w₀.surjective a
    obtain ⟨b,rfl⟩ := w₀.surjective b
    rw [←t.comp,e,e,e]
    exact composition u a b
  · intro a
    obtain ⟨a,rfl⟩ := w₀.surjective a
    rw [e]
    exact ⟨_,(t.crit a).symm,arrow_crit u a⟩
  · intro a i
    obtain ⟨a,rfl⟩ := w₀.surjective a
    rw [e]
    exact ⟨_,(t.act a i).symm,arrow_act u a i⟩
  intro b
  rw [←rank_image u L]
  exact ⟨fun ⟨a,h⟩ => ⟨_,h⟩,fun ⟨a,h⟩ => ⟨_,(e a).trans h⟩⟩

end Realization

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.rank_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Realization.realize
