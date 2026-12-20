import LogicUnity.CrossRepo.JointPinsWellorderWindowCriticalMap

/-!
# The comparison reduces to adjacent critical intervals

A shifted action either fixes its input or crosses exactly one
interval. A normalized projection therefore consists of monotone
maps on individual intervals with compatibility conditions only
between neighboring intervals.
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


local notation "ceil" => upper z
local notation "back" => inverse z

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

variable {f g : Set.Iio o → Set.Iio o}

variable {m r : ℕ}
local notation "I" => fun n => Set.Ico (κ (n+1)) (κ (n+2))
local notation "J" => fun n => Set.Icc (κ n) (κ (n+1))

theorem in_slice (h : κ 1 ≤ a) : ∃ n, a ∈ (I) n := by
  obtain ⟨r,t⟩ := orbit_cofinal z a
  have u : ∃ s, a < κ s := ⟨r,t⟩
  let b := Nat.find u
  have v : a < κ b := Nat.find_spec u
  have c := (kappa_strictMono A z).lt_iff_lt.mp (h.trans_lt v)
  refine ⟨b-2,le_of_not_gt (fun l => Nat.find_min u (show b-2+1 < b by omega) l),?_⟩
  rw [show b-2+2 = b by omega]
  exact v

theorem slice_lt (h : a ∈ (I) n) (t : b ∈ (I) m) (u : n < m) : a < b :=
  h.2.trans_le (((kappa_strictMono A z).monotone (show n+2 ≤ m+1 by omega)).trans t.1)

theorem slice_unique (h : a ∈ (I) n) (t : a ∈ (I) m) : n = m := by
  rcases lt_trichotomy n m with e|e|e
  · exact (lt_irrefl _ (slice_lt z h t e)).elim
  · exact e
  exact (lt_irrefl _ (slice_lt z t h e)).elim

theorem slice_move (h : a ∈ (I) n) (t : k ≤ n) : (U) (k+1) a ∈ (I) (n+1) := by
  have b : (U) (k+1) (κ (n+1)) ≤ (U) (k+1) a :=
    ((A).act_strictMono (D (k+1))).monotone h.1
  have c : (U) (k+1) a < (U) (k+1) (κ (n+2)) := (A).act_strictMono _ h.2
  rw [next_critical z (Nat.succ_le_succ t)] at b
  rw [next_critical z (show k+1 ≤ n+2 by omega)] at c
  exact ⟨b,c⟩

theorem slice_fix (h : a ∈ (I) n) (t : n < k) : (U) (k+1) a = a := by
  have v := h.2.trans_le ((kappa_strictMono A z).monotone (Nat.succ_le_succ t))
  exact (A).crit_fix _ _ (v.trans_eq (crit_uWord _ _ _).symm)

theorem Normalized.slice (h : Normalized z f) (t : a ∈ (I) n) : f a ∈ (J) n :=
  ⟨(h.critical n).ge.trans (h.monotone t.1),
    (h.monotone t.2.le).trans_eq (h.critical (n+1))⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.in_slice
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.slice_move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.slice_fix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Normalized.slice
