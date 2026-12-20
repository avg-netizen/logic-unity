import LogicUnity.CrossRepo.JointPinsWellorderCoreScale

/-!
# Initial ranges for well-founded ranks of bounded comparisons
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}


variable (h : @CountableTest (initial L) (root L))

theorem previous_wf (d : O) (w : validAt) : WellFounded (Previous L d) :=
  Subrelation.wf (fun t => t.2) (from_countable _ w _)

noncomputable def stageRank (d : O) : State O → Ordinal.{u+1} :=
  letI : IsWellFounded _ (Previous L d) := ⟨previous_wf d h⟩
  IsWellFounded.rank (Previous L d)

theorem stage_less (h : validAt) (u : Previous L d s t) :
    stageRank h d s < stageRank h d t := by
  letI : IsWellFounded _ (Previous L d) := ⟨previous_wf d h⟩
  exact IsWellFounded.rank_lt_of_rel u

theorem stage_fill {r : Ordinal.{u+1}} (h : validAt) (v : r < stageRank h d t) :
    ∃ s, Previous L d s t ∧ stageRank h d s = r := by
  letI : IsWellFounded _ (Previous L d) := ⟨previous_wf d h⟩
  induction t using (previous_wf d h).induction with
  | h t ih =>
    change r < IsWellFounded.rank (Previous L d) t at v
    rw [IsWellFounded.rank_eq,Ordinal.lt_iSup_iff] at v
    obtain ⟨⟨b,l⟩,w⟩ := v
    rcases (Order.lt_succ_iff.mp w).eq_or_lt with e|e
    · exact ⟨b,l,e.symm⟩
    obtain ⟨a,k,u⟩ := ih b l e
    exact ⟨a,⟨k.1,Limit.trans _ k.2 l.2⟩,u⟩

noncomputable def chart (a : O) := IsWellFounded.rank (· < ·) a

theorem chart_strict : StrictMono (chart (o:=o)) := WellFoundedLT.rank_strictMono

theorem chart_fill {r : Ordinal.{u+1}} (v : r ≤ chart a) : ∃ b : O, chart b = r :=
  IsWellFounded.mem_range_rank_of_le v


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.stage_less
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.stage_fill
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.chart_fill
