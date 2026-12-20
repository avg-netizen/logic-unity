import LogicUnity.CrossRepo.JointPinsWellorderWindowSlices

/-!
# Assembling local maps on adjacent intervals

Values at the critical endpoints need no explicit equalities.
The target intervals are ordered and can overlap only at their
shared endpoint.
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

variable {v w : ℕ → Set.Iio o → Set.Iio o}

structure Row (n : ℕ) (f : O → O) : Prop where
  monotone : MonotoneOn f ((I) n)
  maps : ∀ a ∈ (I) n, f a ∈ (J) n

def Adjacent (n : ℕ) (f g : O → O) :=
  ∀ k ≤ n, ∀ a ∈ (I) n, g ((U) (k+1) a) ≤ (U) k (f a)

structure Rows (v : ℕ → O → O) : Prop where
  row : ∀ n, Row z n (v n)
  next : ∀ n, Adjacent z n (v n) (v (n+1))

theorem Normalized.rows (h : Normalized z f) : Rows z (fun _ => f) :=
  ⟨fun _ => ⟨h.monotone.monotoneOn _,fun _ e => h.slice z e⟩,fun _ k _ a _ => h.moves k a⟩

noncomputable def assemble (v : ℕ → O → O) (a : O) :=
  if t : κ 1 ≤ a then v (in_slice z t).choose a else κ 0

theorem assembled (h : a ∈ (I) n) : assemble z v a = v n a := by
  have t := ((kappa_strictMono A z).monotone (Nat.succ_le_succ (Nat.zero_le n))).trans h.1
  rw [assemble,dif_pos t,slice_unique z (in_slice z t).choose_spec h]

theorem Rows.mono (h : Rows z v) : Monotone (assemble z v) := by
  intro a b t
  by_cases u : κ 1 ≤ a
  · obtain ⟨n,r⟩ := in_slice z u
    obtain ⟨m,w⟩ := in_slice z (u.trans t)
    rw [assembled z r,assembled z w]
    rcases lt_trichotomy n m with l|rfl|l
    · exact ((h.row _).maps _ r).2.trans
        (((kappa_strictMono A z).monotone l).trans ((h.row _).maps _ w).1)
    · exact (h.row _).monotone r w t
    exact (t.not_gt (slice_lt z w r l)).elim
  rw [assemble,dif_neg u]
  by_cases e : κ 1 ≤ b
  · obtain ⟨n,r⟩ := in_slice z e
    rw [assembled z r]
    exact ((kappa_strictMono A z).monotone (Nat.zero_le _)).trans ((h.row _).maps _ r).1
  rw [assemble,dif_neg e]

theorem Rows.projection (h : Rows z v) : Projection z (assemble z v) := by
  refine ⟨h.mono z,?_⟩
  intro k a
  by_cases u : κ 1 ≤ a
  · obtain ⟨n,t⟩ := in_slice z u
    rcases le_or_gt k n with b|b
    · rw [assembled z t,assembled z (slice_move z t b)]
      exact h.next n k b a t
    rw [slice_fix z t b]
    exact ((A).act_strictMono _).le_apply
  have t := (lt_of_not_ge u).trans_le
    ((kappa_strictMono A z).monotone (Nat.succ_le_succ (Nat.zero_le k)))
  have e : (U) (k+1) a = a := (A).crit_fix _ _ (t.trans_eq (crit_uWord _ _ _).symm)
  rw [e]
  exact ((A).act_strictMono _).le_apply

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Normalized.rows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.assembled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rows.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Rows.projection
