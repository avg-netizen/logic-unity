import LogicUnity.CrossRepo.JointPinsWellorderWindowActionTest

/-!
# Finite iteration of the first critical seed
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

def Layer : ℕ → O → Prop
  | 0, a => a < c₁
  | n+1, a => Generates z (c₀) a ∧ Seed z a (Layer n)

def Core (a : O) := ∃ n, Layer z n a

theorem Core.low (t : a < c₁) : Core z a := ⟨0,t⟩

theorem Core.origin (t : Core z a) : Origin z 0 a := by
  obtain ⟨n,t⟩ := t
  cases n with
  | zero => exact Origin.small z t
  | succ n => exact ⟨c₀,kappa_lt_succ A z _,t.1⟩

theorem Core.closed (t : Core z a) : Seed z a (Core z) := by
  obtain ⟨n,t⟩ := t
  cases n with
  | zero =>
    have h : a < (j) (c₀) := t
    exact (seed_below z h).mono z (fun _ u => Core.low z (u.trans (kappa_lt_succ A z _)))
  | succ n => exact t.2.mono z (fun _ u => ⟨n,u⟩)

theorem Core.into (g : Generates z (c₀) a) (t : Seed z a (Core z)) : Core z a := by
  obtain ⟨n,w⟩ := Seed.pick z (Layer z) t
  exact ⟨n+1,g,w⟩

theorem Core.image (t : Core z a) : Core z ((j) a) :=
  Core.into z (Generates.constant z _ _) ((seed_exact z rfl).mono z (fun _ e => e.symm ▸ t))

theorem Core.action (t : Core z a) (k : ℕ) : Core z ((U) k a) := by
  induction k generalizing a with
  | zero => exact t.image z
  | succ k ih =>
    by_cases e : a < c₁
    · have u : a < κ (k+1) := e.trans_le
        ((kappa_strictMono A z).monotone (Nat.succ_le_succ (Nat.zero_le k)))
      have w : (U) (k+1) a = a := (A).crit_fix _ _ (u.trans_eq (crit_uWord _ _ _).symm)
      exact w.symm ▸ t
    have g : Generates z (c₀) a := by
      obtain ⟨n,h⟩ := t
      cases n with
      | zero => exact (e h).elim
      | succ n => exact h.1
    apply Core.into z (g.trans z (Generates.shift z _ k))
    exact (t.closed z).push z (shift_pair z a k) (fun _ _ u v => v ▸ ih u)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Core.origin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Core.closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Core.into
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Core.action
