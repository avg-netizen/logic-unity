import LogicUnity.CrossRepo.JointPinsWellorderWindowWordTest

/-!
# Only active letters matter

Starting one critical interval apart, evaluate the shifted
word on one input and the ground word on the other. Delete
every letter fixing the current pair. Each remaining letter
crosses exactly one critical interval on both sides.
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

variable {w : List ℕ} {B : Set (Set.Iio o × Set.Iio o)}

variable {E : Set (ℕ × ℕ)} {g' : ℕ × ℕ → Set.Iio o}

variable {m r : ℕ}
local notation "I" => fun n => Set.Ico (κ (n+1)) (κ (n+2))
local notation "K" => fun n => Set.Ico (κ n) (κ (n+1))

theorem ground_move (h : a ∈ (K) n) (t : k ≤ n) : (U) k a ∈ (K) (n+1) := by
  have b : (U) k (κ n) ≤ (U) k a := ((A).act_strictMono (D k)).monotone h.1
  have c : (U) k a < (U) k (κ (n+1)) := (A).act_strictMono _ h.2
  rw [next_critical z t] at b
  rw [next_critical z (show k ≤ n+1 by omega)] at c
  exact ⟨b,c⟩

theorem ground_fix (h : a ∈ (K) n) (t : n < k) : (U) k a = a := by
  have v := h.2.trans_le ((kappa_strictMono A z).monotone t)
  exact (A).crit_fix _ _ (v.trans_eq (crit_uWord _ _ _).symm)

theorem word_levels (h : a ∈ (I) n) (v : p ∈ (K) n) (w : List ℕ) :
    ∃ l, product z w a = product z l a ∧ ground z w p = ground z l p ∧
      product z w a ∈ (I) (n + l.length) ∧ ground z w p ∈ (K) (n + l.length) ∧
      ∀ k ∈ l, k < n + l.length := by
  induction w with
  | nil => exact ⟨[],rfl,rfl,h,v,by simp⟩
  | cons k w ih =>
    obtain ⟨l,t,u,b,c,e⟩ := ih
    rw [product,ground]
    rcases le_or_gt k (n + l.length) with r|r
    · refine ⟨k::l,congrArg _ t,congrArg _ u,slice_move z b r,ground_move z c r,?_⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.lt_succ_of_le r
      exact Nat.lt_succ_of_lt (e _ m)
    rw [slice_fix z b r,ground_fix z c r]
    exact ⟨l,t,u,b,c,e⟩

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.ground_move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.ground_fix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.word_levels
