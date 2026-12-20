import LogicUnity.CrossRepo.JointPinsWellorderCoreSchedule

/-!
# One simultaneous assignment of ground functions on the entire hull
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

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}

local notation "large" => Seed z (κ 0)
variable {χ τ : Set.Iio o → Set.Iio o}
variable {T : Finset (Set.Iio o) → Set.Iio o → Prop}

variable {Q : (Set.Iio o → Set.Iio o) → Finset (Set.Iio o) → Set.Iio o → Prop}
variable {y : ℕ → Set.Iio o}


def InHull (a : O) := ∃ n, HullLevel z n a

theorem HullLevel.action (t : HullLevel z n a) (k : ℕ) : HullLevel z (n+1) ((U) k a) := by
  induction k generalizing a n with
  | zero => exact ⟨fun _ => a,Value.constant z _ _,fun _ _ => t⟩
  | succ k ih =>
    cases n with
    | zero =>
      have l : a < c₀ := t
      have e : (U) (k+1) a = a := (A).crit_fix _ _ ((l.trans
        (kappa_strictMono A z (Nat.zero_lt_succ k))).trans_eq (crit_uWord _ _ _).symm)
      rw [e]
      exact HullLevel.constant z _ l
    | succ n =>
      obtain ⟨f,w,u⟩ := t
      exact ⟨_,w.comp z (Value.shift z _ k),fun _ b => ih (u _ b)⟩

theorem InHull.action (t : InHull z a) (k : ℕ) : InHull z ((U) k a) := by
  obtain ⟨n,t⟩ := t
  exact ⟨_,t.action z k⟩

theorem InHull.generated (t : InHull z a) :
    ∃ f, Value z (c₀) f a ∧ ∀ b < c₀, InHull z (f b) := by
  obtain ⟨_|n,u⟩ := t
  · obtain ⟨f,r,v⟩ := HullLevel.constant z 1 (a:=a) u
    exact ⟨f,r,fun _ b => ⟨_,v _ b⟩⟩
  obtain ⟨f,r,v⟩ := u
  exact ⟨f,r,fun _ b => ⟨_,v _ b⟩⟩

noncomputable def unpack (a : O) : O → O := by
  classical
  exact if h : InHull z a then (h.generated z).choose else id

theorem InHull.value (h : InHull z a) : Value z (c₀) (unpack z a) a := by
  rw [unpack,dif_pos h]
  exact (h.generated z).choose_spec.1

theorem InHull.produced (h : InHull z a) (l : b < c₀) : InHull z (unpack z a b) := by
  rw [unpack,dif_pos h]
  exact (h.generated z).choose_spec.2 _ l


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.generated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.produced
