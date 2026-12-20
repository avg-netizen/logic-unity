import LogicUnity.CrossRepo.JointPinsCardinalRelabelChoice

/-!
# A closed action for each sequence of jump choices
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

open Reindex (initial initial_on initial_after initial_mono)
local notation "H₀" => hidden S₀ (gen L)
local notation "μ" => fun n => EmbeddingAlgebra.crit S₀ (H₀ n)
local notation "Q₀" => onSlots L

variable (h : StrictMono f) (b : ℕ → Bool)

noncomputable def phase : ℕ → ℕ → ℕ
  | 0 => Q₀ (initial_mono h 2)
  | n+1 => phase n ∘ block L n (extra f n) (b n)

theorem phase_closed (n : ℕ) : RealizeClosedShifts.Closed L (phase L h b n) := by
  induction n with
  | zero => exact closed _ _
  | succ n t => exact t.comp (block_closed _ _ _ _)

theorem phase_axis (n i : ℕ) :
    phase L h b n (κ₀ i) = κ₀ (initial f (n+2) i) := by
  induction n generalizing i with
  | zero => exact acts L _ _
  | succ n t =>
    rw [phase,Function.comp_apply,block_axis,t]
    exact congrArg (κ₀) (congrFun (new_prefix h n).symm _)

theorem stable (d : n ≤ j) (t : i ≤ κ₀ (n+2)) :
    phase L h b j i = phase L h b n i := by
  induction j,d using Nat.le_induction with
  | base => rfl
  | succ j e r =>
    have u := t.trans ((kappa_strictMono S₀ (gen L)).monotone (Nat.add_le_add_right e 2))
    rw [phase,Function.comp_apply,block_fixed L _ _ u,r]

noncomputable def branch (i : ℕ) := phase L h b i i

theorem branch_at (t : i ≤ κ₀ (n+2)) : branch L h b i = phase L h b n i := by
  rcases le_total i n with d|d
  · have p : i ≤ κ₀ (i+2) :=
      (Nat.le_add_right _ _).trans ((kappa_strictMono S₀ (gen L)).id_le _)
    exact (stable L h b d p).symm
  exact stable L h b d t

theorem branch_closed : RealizeClosedShifts.Closed L (branch L h b) := by
  apply RealizeClosedShifts.of_finite
  intro n
  have t : n ≤ κ₀ (n+2) :=
    (Nat.le_add_right _ _).trans ((kappa_strictMono S₀ (gen L)).id_le _)
  exact ⟨_,phase_closed L h b n,fun _ u => branch_at L h b (u.trans t)⟩

theorem branch_axis (n : ℕ) :
    branch L h b (κ₀ n) = κ₀ (f n) := by
  have u : n ≤ n+2 := Nat.le_add_right _ _
  rw [branch_at L h b ((kappa_strictMono S₀ (gen L)).monotone u),phase_axis,
    initial_on h u]

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.phase_closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.phase_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.stable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.branch_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.branch_closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.branch_axis
