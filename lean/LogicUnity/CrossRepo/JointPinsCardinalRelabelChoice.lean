import LogicUnity.CrossRepo.JointPinsCardinalRelabelJumps

/-!
# Two closed actions at each positive jump, distinguished inside the preceding interval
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

noncomputable def block (n p : ℕ) (b : Bool) :=
  if b = true ∧ 0 < p then
    (S₀).act (H₀ n) ∘ Q₀ (holes_mono n (p-1))
  else Q₀ (holes_mono n p)

theorem block_closed (n p : ℕ) (b : Bool) : RealizeClosedShifts.Closed L (block L n p b) := by
  unfold block
  split
  · have t : RealizeClosedShifts.Closed L ((S₀).act (H₀ n)) := (H₀ n).prop.1
    exact t.comp (closed _ _)
  exact closed _ _

theorem block_axis (n p : ℕ) (b : Bool) (i : ℕ) :
    block L n p b (κ₀ i) = κ₀ (holes n p i) := by
  unfold block
  split
  next y =>
    rw [Function.comp_apply,acts,hidden_axis]
    exact congrArg (κ₀) (congrFun ((holes_add n (p-1)).trans
      (congrArg (holes n) (Nat.sub_add_cancel y.2))) i)
  exact acts L _ _

theorem holes_fixed (p : ℕ) (t : i < κ₀ (n+3)) :
    Q₀ (holes_mono n p) i = i :=
  walk_fix S₀ (gen L) (covers L) _ (n:=n+3) (fun _ v => if_pos v) t

theorem block_fixed (p : ℕ) (b : Bool) (t : i ≤ κ₀ (n+2)) :
    block L n p b i = i := by
  have u := t.trans_lt (kappa_lt_succ S₀ (gen L) (n+2))
  unfold block
  split
  · rw [Function.comp_apply,holes_fixed L _ u]
    exact (S₀).crit_fix _ _ (t.trans_lt (hidden_crit S₀ (gen L) n).1)
  exact holes_fixed L _ u

theorem block_two (r : 0 < p) :
    block L n p false ((μ) n) < block L n p true ((μ) n) := by
  have y := (hidden_crit S₀ (gen L) n).2
  rw [block,if_neg (by simp),block,if_pos ⟨rfl,r⟩,Function.comp_apply,
    holes_fixed L _ y,holes_fixed L _ y]
  exact (S₀).crit_lt _

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.block_closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.block_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.holes_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.block_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.block_two
