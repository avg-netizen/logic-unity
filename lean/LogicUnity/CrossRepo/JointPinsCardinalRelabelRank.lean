import LogicUnity.CrossRepo.JointPinsCardinalRelabelLiteral

/-!
# All increasing relabelings give the native rank reindexings

The construction by slot limits and the construction by finite
critical prefixes agree on every rank object.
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

variable {o : Ordinal.{w}} {ho : Order.IsSuccPrelimit o}
local notation "A₁" => universeAlgebra ho
local notation "C₁" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ₁" => kappa A₁ z
local notation "P" => Rank.position z.val z.prop
local notation "V" => levels o
open Rank.Completion

theorem rank_axis (n : ℕ) : P (κ₀ n) = κ₁ n := by
  induction n with
  | zero =>
    have h := arrow_crit z (gen L)
    rw [Rank.Completion.generator] at h
    exact h.symm
  | succ n ih =>
    have h := arrow_act z (gen L) (κ₀ n)
    rw [Rank.Completion.generator,ih] at h
    exact h.symm

noncomputable def rankMap (h : StrictMono f) := Rank.Completion.extend z (closed L h)

theorem rank_id : rankMap L z (strictMono_id (α:=ℕ)) = id :=
  (Rank.Completion.faithful z (closed L _) (RealizeClosedShifts.unit L)).mpr (unit L)
    |>.trans (Rank.Completion.identity z L)

theorem rank_skip (i : ℕ) : rankMap L z (skipAt_mono i) = (uWord A₁ z i).val.val := by
  let v := uWord S₀ (gen L) i
  have k : Rank.Completion.arrow z v = uWord A₁ z i := by
    unfold v
    rw [←u_eval,←u_eval]
    exact term_lift z L (uL i)
  exact ((Rank.Completion.faithful z (closed L (skipAt_mono i)) v.prop.1).mpr
    (omit_slot L i)).trans (congrArg (fun a : Self ho => a.val.val) k)

theorem rank_comp (h : StrictMono f) (k : StrictMono g) :
    rankMap L z (h.comp k) = rankMap L z h ∘ rankMap L z k :=
  ((Rank.Completion.faithful z (closed L (h.comp k)) ((closed L h).comp (closed L k))).mpr
    (compose L h k)).trans (extend_comp z _ _)

theorem rank_word (l : List ℕ) : rankMap L z (strict l) = Reindex.onRank z l := by
  induction l with
  | nil => exact rank_id L z
  | cons p l ih =>
    change rankMap L z ((skipAt_mono p).comp (strict l)) = _
    rw [rank_comp L z (skipAt_mono p) (strict l),rank_skip,ih]
    rfl

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_skip
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_word
