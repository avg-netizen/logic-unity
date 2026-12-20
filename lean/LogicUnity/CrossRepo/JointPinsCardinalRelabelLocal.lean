import LogicUnity.CrossRepo.JointPinsCardinalRelabelWord

/-!
# The exact finite window of a composition

This statement does not require a cofinal critical sequence. It
holds on every bounded interval up to any critical iterate.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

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

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable (B : EmbeddingAlgebra.{u,v} X) (z : B.A)
local notation "κ" => kappa B z
local notation "U" => fun n => B.act (uWord B z n)

theorem agree {l r : List ℕ} (h : ∀ i < n, route l i = route r i)
    {x : X} (d : x < κ n) : path B z l x = path B z r x := by
  by_cases t : ∃ i, i < n ∧ i < route l i
  · let a := Nat.find t
    obtain ⟨s,w⟩ := Nat.find_spec t
    have e : ∀ i < a, route l i = i := fun i p =>
      le_antisymm (not_lt.mp (fun q => Nat.find_min t p ⟨p.trans s,q⟩)) ((strict l).id_le _)
    have b : ∀ i < a, route r i = i := fun i p => (h _ (p.trans s)).symm.trans (e i p)
    obtain ⟨u,p,f⟩ := peel B z e w
    obtain ⟨v,_,g⟩ := peel B z b (w.trans_eq (h a s))
    have r : ∀ i < n, route u i = route v i := by
      intro i q
      apply (skipAt_mono a).injective
      exact (congrFun (path_eq B z f) i).symm.trans
        ((h i q).trans (congrFun (path_eq B z g) i))
    rw [f,g,path,path,Function.comp_apply,Function.comp_apply,agree r d]
  have e : ∀ i < n, route l i = i := fun i p =>
    le_antisymm (not_lt.mp (fun q => t ⟨i,p,q⟩)) ((strict l).id_le _)
  have b : ∀ i < n, route r i = i := fun i p => (h i p).symm.trans (e i p)
  exact (path_fix B z e d).trans (path_fix B z b d).symm
termination_by l.length
decreasing_by omega

theorem agreement_iff (n : ℕ) :
    (∀ x < κ n, path B z l x = path B z r x) ↔ ∀ i < n, route l i = route r i := by
  refine ⟨?_,fun h _ d => agree B z h d⟩
  intro h i p
  exact (kappa_strictMono B z).injective ((path_axis B z l i).symm.trans
    ((h _ (kappa_strictMono B z p)).trans (path_axis B z r i)))

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.agree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.agreement_iff
