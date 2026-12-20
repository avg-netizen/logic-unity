import LogicUnity.CrossRepo.JointPinsWellorderCoreSup
import LogicUnity.CrossRepo.JointPinsWellorderBeforeCritical

/-!
# Closure of each positive hull layer under suprema of length at most κ₀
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

theorem HullLevel.more (t : HullLevel z n a) : HullLevel z (n+1) a := by
  induction n generalizing a with
  | zero => exact HullLevel.constant z _ t
  | succ n ih =>
    obtain ⟨f,b,v⟩ := t
    exact ⟨f,b,fun _ l => ih (v _ l)⟩

theorem HullLevel.pullSup (t : ∀ i < d, HullLevel z (n+1) (f i)) :
    ∃ G : O → O → O, ∀ i < d,
      Value z (c₀) (G i) (f i) ∧ ∀ b < c₀, HullLevel z n (G i b) := by
  classical
  have s (i) : ∃ r, i < d → Value z (c₀) r (f i) ∧ ∀ b < c₀, HullLevel z n (r b) := by
    by_cases l : i < d
    · obtain ⟨r,v,u⟩ := t i l
      exact ⟨r,fun _ => ⟨v,u⟩⟩
    exact ⟨id,fun h => (l h).elim⟩
  choose G h using s
  exact ⟨_,h⟩

theorem HullLevel.short (m : d < c₀) (t : ∀ i < d, HullLevel z n (f i)) :
    HullLevel z n (capSup d f) := by
  induction n generalizing d f with
  | zero =>
    have h : Gap z (c₀) (c₀) := critical_gap z 0
    obtain ⟨a,w,u⟩ := h.regular z m f t
    exact (capSup_le (fun i l => (u i l).le)).trans_lt w
  | succ n ih =>
    obtain ⟨G,w⟩ := HullLevel.pullSup z t
    have e := Value.constant z (c₀) d
    rw [show (j) d = d from (A).crit_fix _ _ m] at e
    have v := e.capSup z m.le (fun i l => (w i l).1)
      (fun i b => ((t i b).lt z).le)
    exact ⟨_,v,fun _ b => ih m (fun i l => (w i l).2 _ b)⟩

theorem HullLevel.diagonal (t : ∀ i < c₀, HullLevel z (n+1) (f i)) :
    HullLevel z (n+1) (capSup (c₀) f) := by
  obtain ⟨G,w⟩ := HullLevel.pullSup z t
  have v := (Value.refl z (c₀)).capSup z le_rfl (fun i l => (w i l).1)
    (fun i b => ((t i b).lt z).le)
  exact ⟨_,v,fun _ b => HullLevel.short z b (fun i l => (w i (l.trans b)).2 _ b)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.more
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.short
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.HullLevel.diagonal
