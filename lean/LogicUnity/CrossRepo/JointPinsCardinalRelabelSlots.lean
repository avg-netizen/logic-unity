import LogicUnity.CrossRepo.JointPinsCardinalRelabelTail

/-!
# The full monoid of increasing maps inside the completed slots

All finite paths are available by composition. Every increasing
index map gives a closed slot map because its restriction below
any position agrees with a sufficiently long finite path.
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

variable (L : Leveled)
local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L
local notation "κ₀" => kappa S₀ (gen L)
open Full.Limit (step read_slot)

theorem covers : Covers S₀ (gen L) := fun i =>
  ⟨i+1,(Nat.lt_succ_self i).trans_le ((kappa_strictMono S₀ (gen L)).id_le _)⟩

noncomputable def onSlots (h : StrictMono f) :=
  walk S₀ (gen L) (covers L) h

theorem path_closed (l : List ℕ) :
    RealizeClosedShifts.Closed L (path S₀ (gen L) l) := by
  induction l with
  | nil => exact RealizeClosedShifts.unit L
  | cons p l h =>
    have w : RealizeClosedShifts.Closed L (step (D:=S₀) (gen L) p) := by
      rw [read_slot]
      exact RealizeClosedShifts.word _ _
    exact w.comp h

theorem closed (h : StrictMono f) : RealizeClosedShifts.Closed L (onSlots L h) := by
  apply RealizeClosedShifts.of_finite
  intro N
  obtain ⟨n,t⟩ := covers L N
  exact ⟨_,path_closed L (word h n),fun i k =>
    walk_at S₀ (gen L) (covers L) h (fun _ p => match_word h p.le) (k.trans_lt t)⟩

theorem compose (h : StrictMono f) (k : StrictMono g) :
    onSlots L (h.comp k) = onSlots L h ∘ onSlots L k :=
  walk_comp S₀ (gen L) (covers L) h k

theorem acts (h : StrictMono f) (i : ℕ) : onSlots L h (κ₀ i) = κ₀ (f i) :=
  walk_axis S₀ (gen L) (covers L) h i

theorem faithful (h : StrictMono f) (k : StrictMono g) :
    onSlots L h = onSlots L k ↔ f = g :=
  walk_eq S₀ (gen L) (covers L) h k

theorem unit : onSlots L (strictMono_id (α:=ℕ)) = id :=
  walk_id S₀ (gen L) (covers L)

theorem id_iff (h : StrictMono f) : onSlots L h = id ↔ f = id :=
  by rw [←unit L,faithful,unit]

theorem omit_slot (i : ℕ) : onSlots L (skipAt_mono i) = step (D:=S₀) (gen L) i :=
  walk_omit S₀ (gen L) (covers L) i

noncomputable def arrow (h : StrictMono f) (k : f ≠ id) : Active L :=
  ⟨onSlots L h,closed L h,mt (id_iff L h).mp k⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.covers
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.path_closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.compose
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.acts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.unit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.id_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.omit_slot
