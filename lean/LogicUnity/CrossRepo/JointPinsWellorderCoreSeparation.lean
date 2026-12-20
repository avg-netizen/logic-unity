import LogicUnity.CrossRepo.JointPinsWellorderCoreRound
import LogicUnity.CrossRepo.JointPinsWellorderWindowLiftLocal

/-!
# Exactly the same pairs are separated after every increasing reindexing of the orbit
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

theorem separates_action (k : ℕ) : Separates z ((U) k a) ((U) k b) ↔ Separates z a b := by
  constructor
  · rintro ⟨p,t,l,u⟩
    refine ⟨_,t.inverse z k,?_,inverse_le z u⟩
    exact ((A).act_strictMono (D k)).lt_iff_lt.mp (l.trans_le (le_inverse z k p))
  rintro ⟨p,t,l,u⟩
  exact ⟨_,t.action z k,(A).act_strictMono _ l,((A).act_strictMono _).monotone u⟩

theorem separates_word (w : List ℕ) :
    Separates z (ground z w a) (ground z w b) ↔ Separates z a b := by
  induction w with
  | nil => rfl
  | cons k w ih => rw [ground,ground,separates_action,ih]

theorem lift_pair_word (h : StrictMono σ) (a b : O) :
    ∃ w, liftIndex z h a = ground z w a ∧ liftIndex z h b = ground z w b := by
  obtain ⟨n,m⟩ := orbit_cofinal z (max a b)
  obtain ⟨w,t⟩ := approximate h n
  obtain ⟨u,v⟩ := max_lt_iff.mp m
  have s (x) (r : x < κ n) := lift_agree z (strict w) h (fun i y => t i y.le) r
  exact ⟨w,(s _ u).symm.trans (lift_ground z w a),(s _ v).symm.trans (lift_ground z w b)⟩

theorem separates_lift (h : StrictMono σ) :
    Separates z (liftIndex z h a) (liftIndex z h b) ↔ Separates z a b := by
  obtain ⟨w,t,r⟩ := lift_pair_word z h a b
  rw [t,r,separates_word]

theorem separates_up (h : a ≤ p) (t : q ≤ b) (v : Separates z p q) : Separates z a b := by
  obtain ⟨x,w,l,u⟩ := v
  exact ⟨_,w,h.trans_lt l,u.trans t⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.separates_action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.separates_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.separates_lift
