import LogicUnity.CrossRepo.JointPinsCardinalRelabelRankFiber

/-!
# The branch factors at every bounded stage through a closed high action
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

theorem suffix (d : n ≤ j) : ∃ r, RealizeClosedShifts.Closed L r ∧
    phase L h b j = phase L h b n ∘ r := by
  induction j,d using Nat.le_induction with
  | base => exact ⟨_,RealizeClosedShifts.unit L,rfl⟩
  | succ j e t =>
    obtain ⟨r,u,v⟩ := t
    exact ⟨_,u.comp (block_closed L j (extra f j) (b j)),by rw [phase,v];rfl⟩

theorem factor_at (n : ℕ) : ∃ r, RealizeClosedShifts.Closed L r ∧
    (∀ i ≤ κ₀ (n+2), r i = i) ∧ branch L h b = phase L h b n ∘ r := by
  have d := (phase_closed L h b n).mono.injective
  let r := Function.invFun (phase L h b n) ∘ branch L h b
  have high (k) : ∃ v, RealizeClosedShifts.Closed L v ∧
      ∀ i ≤ k, branch L h b i = phase L h b n (v i) := by
    obtain ⟨v,u,t⟩ := suffix L h b (le_max_left n k)
    refine ⟨v,u,fun i y => ?_⟩
    have e : i ≤ κ₀ (max n k + 2) :=
      ((y.trans (le_max_right ..)).trans (Nat.le_add_right _ _)).trans
        ((kappa_strictMono S₀ (gen L)).id_le _)
    rw [branch_at L h b e,t,Function.comp_apply]
  refine ⟨r,RealizeClosedShifts.of_finite L _ ?_,?_,?_⟩
  · intro k
    obtain ⟨v,u,t⟩ := high k
    refine ⟨v,u,fun i y => ?_⟩
    unfold r
    rw [Function.comp_apply,t i y,Function.leftInverse_invFun d]
  · intro i y
    unfold r
    rw [Function.comp_apply,branch_at L h b y,Function.leftInverse_invFun d]
  funext i
  obtain ⟨v,_,t⟩ := high i
  unfold r
  rw [Function.comp_apply,Function.comp_apply,t i le_rfl,Function.leftInverse_invFun d]

theorem standard_prefix (n : ℕ) :
    phase L h (fun _ => false) n = Q₀ (initial_mono h (n+2)) := by
  induction n with
  | zero => rfl
  | succ n v =>
    rw [phase,v,block,if_neg (by simp),←compose L (initial_mono h (n+2))
      (holes_mono n (extra f n))]
    exact (faithful L _ _).mpr (new_prefix h n).symm

theorem factor_standard (s : ∀ i < n, b i = false) :
    ∃ r, RealizeClosedShifts.Closed L r ∧ (∀ i ≤ κ₀ (n+2), r i = i) ∧
    branch L h b = Q₀ (initial_mono h (n+2)) ∘ r := by
  obtain ⟨r,t,y,u⟩ := factor_at L h b n
  rw [prefix_same L h b (fun _ => false) (fun i v _ => s i v),standard_prefix] at u
  exact ⟨r,t,y,u⟩

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.suffix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.factor_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.standard_prefix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.factor_standard
