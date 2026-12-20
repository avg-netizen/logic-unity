import LogicUnity.CrossRepo.JointPinsWellorderCoreDepth

/-!
# Rounding strictly upward to the least point of the single critical seed hull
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

theorem InHull.evaluate (t : InHull z p) (u : Value z p g q)
    (s : Seed z p (fun a => InHull z (g a))) : InHull z q :=
  InHull.into z ((t.value z).comp z u) ((t.value z).pull z s)

theorem InHull.orbit (n : ℕ) : InHull z (κ n) := by
  induction n with
  | zero =>
    exact InHull.into z (Value.refl z _)
      ((base_seed z).mono z (fun _ t => ⟨0,t⟩))
  | succ n ih => exact ih.action z 0

theorem hull_above (a : O) : {t | a < t ∧ InHull z t}.Nonempty := by
  obtain ⟨n,l⟩ := orbit_cofinal z a
  exact ⟨_,l,InHull.orbit z n⟩

noncomputable def hullRound (a : O) : O := wellFounded_lt.min _ (hull_above z a)

theorem hullRound_spec (a : O) : a < hullRound z a ∧ InHull z (hullRound z a) :=
  wellFounded_lt.min_mem _ (hull_above z a)

theorem hullRound_le (t : a < b) (w : InHull z b) : hullRound z a ≤ b :=
  wellFounded_lt.min_le (show b ∈ {t | a < t ∧ InHull z t} from ⟨t,w⟩)

theorem hullRound_mono : Monotone (hullRound z) := by
  intro a b t
  exact hullRound_le z (t.trans_lt (hullRound_spec z b).1) (hullRound_spec z b).2

theorem hullRound_action (k : ℕ) (a : O) :
    hullRound z ((U) k a) ≤ (U) k (hullRound z a) :=
  hullRound_le z ((A).act_strictMono (D k) (hullRound_spec z a).1)
    ((hullRound_spec z a).2.action z k)

def Separates (a b : O) := ∃ p, InHull z p ∧ a < p ∧ p ≤ b

theorem separates_iff : Separates z a b ↔ hullRound z a < hullRound z b := by
  constructor
  · rintro ⟨p,w,u,t⟩
    exact ((hullRound_le z u w).trans t).trans_lt (hullRound_spec z b).1
  intro h
  exact ⟨_,(hullRound_spec z a).2,(hullRound_spec z a).1,
    le_of_not_gt (fun l => h.not_ge (hullRound_le z l (hullRound_spec z a).2))⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.InHull.evaluate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.hullRound_spec
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.hullRound_action
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.separates_iff
