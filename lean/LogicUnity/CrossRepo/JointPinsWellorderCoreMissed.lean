import LogicUnity.CrossRepo.JointPinsWellorderCoreSuccessor
import LogicUnity.CrossRepo.JointPinsWellorderCoreSeparatedCopy

/-!
# One closed interval of genuine critical points missed under every reindexing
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

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

open Reindex
variable {σ : ℕ → ℕ}
variable {w : List ℕ}
variable {y : ℕ → Set.Iio o}
local notation "γ" => RealizeAbstractTables.gamma A z

theorem ground_increasing (w : List ℕ) : StrictMono (ground z w) := by
  induction w with
  | nil => exact strictMono_id
  | cons k w ih => exact ((A).act_strictMono (D k)).comp ih

theorem lift_increasing (h : StrictMono σ) : StrictMono (liftIndex z h) := by
  intro p q u
  obtain ⟨w,l,r⟩ := lift_pair_word z h p q
  rw [l,r]
  exact ground_increasing z w u

def MissedInterval (a b : O) :=
  ∀ σ : ℕ → ℕ, ∀ h : StrictMono σ,
    ∀ p, liftIndex z h a ≤ p → p ≤ liftIndex z h b → ¬InHull z p

theorem missed_iff (t : a < b) : MissedInterval z a b ↔ ¬ForwardGap z a b := by
  constructor
  · rintro v ⟨σ,h,p,u,l,r⟩
    exact v _ h _ l.le r u
  intro v σ h
  exact missed z (fun q => v ⟨_,h,q⟩) (lift_increasing z h t)

theorem missed_copy (h : ¬validAt) (w : WeakCopy z L y) (s : StrictMono y) :
    ∃ i, MissedInterval z (y i) (y (i+1)) := by
  by_contra! t
  apply h
  exact (split_iff z).mp ⟨_,w,fun i => of_not_not
    (fun m => t i ((missed_iff z (s (Nat.lt_succ_self _))).mpr m))⟩

theorem missed_gamma (h : ¬Critical) :
    ∃ i, MissedInterval z ((γ) i) ((γ) (i+1)) := by
  let L₀ := leveled_of_F (Strong.total (a:=z.val) z.prop)
  exact missed_copy z (fun t => h ⟨L₀,t⟩) (weak_gamma z L₀)
    (RealizeAbstractTables.strict A z)

theorem critical_of_split_gamma (w : ∀ i, ForwardGap z ((γ) i) ((γ) (i+1))) : Critical := by
  let L₀ := leveled_of_F (Strong.total (a:=z.val) z.prop)
  exact (critical_splits z).mpr ⟨L₀,_,weak_gamma z L₀,w⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.missed_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.missed_copy
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.missed_gamma
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_of_split_gamma
