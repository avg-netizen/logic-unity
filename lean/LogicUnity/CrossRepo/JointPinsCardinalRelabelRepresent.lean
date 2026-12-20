import LogicUnity.CrossRepo.JointPinsCardinalRelabelSuffix

/-!
# Transporting the closed monoid through any completed chart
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

variable (t₀ : Chart L B C z a w)
variable (r : RealizeClosedShifts.Closed L f) (t : RealizeClosedShifts.Closed L g)

noncomputable def perform (B : EmbeddingAlgebra X) (w : Active L ≃ B.A)
    (r : RealizeClosedShifts.Closed L f) : X → X := by
  classical
  exact if y : f = id then id else B.act (w ⟨f,r,y⟩)

theorem perform_eq (q : f ≠ id) : perform B w r = B.act (w ⟨f,r,q⟩) := dif_neg q

theorem perform_id : perform B w (RealizeClosedShifts.unit L) = id := dif_pos rfl

theorem perform_run (h : StrictMono f) : perform B w (closed L h) = run B w h := by
  by_cases d : f = id
  · subst f
    rw [run_id]
    exact dif_pos (unit L)
  rw [perform_eq _ (mt (id_iff L h).mp d),run_eq h d]
  rfl

theorem perform_congr (q : f = g) : perform B w r = perform B w t := by
  subst g
  rfl

include t₀

theorem perform_comp : perform B w (r.comp t) = perform B w r ∘ perform B w t := by
  by_cases p : f = id
  · subst f
    rw [perform_id]
    rfl
  by_cases q : g = id
  · subst g
    rw [perform_id]
    rfl
  rw [perform_eq _ (comp_ne r.mono t.mono p),perform_eq r p,perform_eq t q]
  have m := t₀.comp ⟨f,r,p⟩ ⟨g,t,q⟩
  exact (congrArg B.act m).trans (funext (C.act_comp _ _))

theorem perform_low (v : ∀ i ≤ n, f i = i) {x : X} (s : x ≤ a n) :
    perform B w r x = x := by
  by_cases p : f = id
  · subst f
    rw [perform_id]
    rfl
  rw [perform_eq r p]
  apply B.crit_fix
  rw [←t₀.crit]
  apply s.trans_lt
  apply t₀.strict
  by_contra! d
  exact (first_cut ⟨f,r,p⟩).2.ne' (v _ d)

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_run
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_congr
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.perform_low
