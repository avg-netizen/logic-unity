import LogicUnity.CrossRepo.JointPinsCardinalRelabelSlots

/-!
# The increasing-map action in an arbitrary completed chart

The action on all objects is forced by the arrow multiplication
and critical-point rules. The position embedding alone need not
be surjective.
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

noncomputable def run (B : EmbeddingAlgebra X) (w : Active L ≃ B.A)
    (h : StrictMono f) : X → X := by
  classical
  exact if k : f = id then id else B.act (w (arrow L h k))

theorem run_eq (h : StrictMono f) (k : f ≠ id) : run B w h = B.act (w (arrow L h k)) :=
  dif_neg k

theorem run_id : run B w (strictMono_id (α:=ℕ)) = id := dif_pos rfl

theorem comp_ne (h : StrictMono f) (k : StrictMono g) (t : f ≠ id) : f ∘ g ≠ id := by
  intro e
  apply t
  funext i
  exact le_antisymm ((h.monotone (k.id_le i)).trans_eq (congrFun e i)) (h.id_le _)

variable (t : Chart L B C z a w)
include t

theorem run_comp (h : StrictMono f) (k : StrictMono g) :
    run B w (h.comp k) = run B w h ∘ run B w k := by
  by_cases u : f = id
  · subst f
    rw [run_id]
    rfl
  by_cases v : g = id
  · subst g
    rw [run_id]
    rfl
  rw [run_eq _ (comp_ne h k u),run_eq _ u,run_eq _ v]
  have e : arrow L (h.comp k) (comp_ne h k u) =
      RealizeClosedShifts.compose (arrow L h u) (arrow L k v) := Subtype.ext (compose L h k)
  rw [e,t.comp]
  exact funext (C.act_comp _ _)

theorem run_skip (i : ℕ) : run B w (skipAt_mono i) = B.act (uWord B z i) := by
  have k : skipAt i ≠ id := fun e => by simpa [skipAt] using congrFun e i
  rw [run_eq _ k,←map_word t]
  exact congrArg (fun b => B.act (w b)) (Subtype.ext (omit_slot L i))

theorem run_word (l : List ℕ) : run B w (strict l) = path B z l := by
  induction l with
  | nil => exact run_id
  | cons p l h =>
    change run B w ((skipAt_mono p).comp (strict l)) = _
    rw [run_comp t (skipAt_mono p) (strict l),run_skip t,h]
    rfl

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.run_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.run_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.comp_ne
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.run_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.run_skip
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.run_word
