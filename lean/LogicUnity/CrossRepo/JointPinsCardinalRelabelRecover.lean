import LogicUnity.CrossRepo.JointPinsCardinalRelabelFork

/-!
# Recovering each choice from one bounded value of the action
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

variable (c : ℕ → Bool)

theorem prefix_same (d : ∀ i < n, i ∈ jumps f → b i = c i) :
    phase L h b n = phase L h c n := by
  induction n with
  | zero => rfl
  | succ n r =>
    rw [phase,phase,r (fun _ p => d _ (p.trans (Nat.lt_succ_self _)))]
    by_cases t : 0 < extra f n
    · rw [d n (Nat.lt_succ_self _) t]
    simp [block,t]

theorem recover (r : n ∈ jumps f)
    (d : ∀ i < n, i ∈ jumps f → b i = c i) :
    branch L h b ((μ) n) = branch L h c ((μ) n) ↔ b n = c n := by
  have p : (μ) n ≤ κ₀ (n+1+2) := (hidden_crit S₀ (gen L) n).2.le
  rw [branch_at L h b p,branch_at L h c p,phase,phase,Function.comp_apply,Function.comp_apply,
    prefix_same L h b c d,(phase_closed L h c n).mono.injective.eq_iff]
  have y := block_two L (n:=n) (p:=extra f n) r
  cases b n <;> cases c n <;> simp [y.ne,y.ne']

theorem branch_iff :
    branch L h b = branch L h c ↔ ∀ i ∈ jumps f, b i = c i := by
  constructor
  · intro t i
    induction i using Nat.strong_induction_on with
    | h i v =>
      intro r
      exact (recover L h b c r v).mp (congrFun t _)
  intro q
  funext i
  exact congrFun (prefix_same L h b c (n:=i) (fun j _ => q j)) i

noncomputable def fillBits (y : jumps f → Bool) (i : ℕ) : Bool := by
  classical
  exact if p : i ∈ jumps f then y ⟨i,p⟩ else false

theorem distinct : Function.Injective (fun y : jumps f → Bool => branch L h (fillBits y)) := by
  intro y v t
  funext x
  have r := (branch_iff L h (fillBits y) (fillBits v)).mp t x.val x.property
  simpa [fillBits,x.property] using r

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.prefix_same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.recover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.branch_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.distinct
