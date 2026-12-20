import LogicUnity.CrossRepo.JointPinsWellorderWindowWordInsert

/-!
# The exact remaining comparisons use only decreasing words

Between intervals numbered n and m, only strictly decreasing
words below m of length m − n can impose a strict constraint.
Shorter words fail the source test. Longer ones already give a
strict upper bound in the target interval.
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

theorem sorted_levels (h : a ∈ (I) n) (v : p ∈ (K) n) (w : List ℕ) :
    ∃ l : List ℕ, SortedBelow (n + l.length) l ∧
      product z w a = product z l a ∧ ground z w p = ground z l p ∧
      product z w a ∈ (I) (n + l.length) ∧ ground z w p ∈ (K) (n + l.length) := by
  induction w with
  | nil => exact ⟨[],⟨by simp,by simp⟩,rfl,rfl,h,v⟩
  | cons k w ih =>
    obtain ⟨l,t,r,s,b,c⟩ := ih
    rw [product,ground]
    rcases le_or_gt k (n + l.length) with e|e
    · obtain ⟨q,u,g,j',y⟩ := insert_action z a p t e
      refine ⟨q,?_,(congrArg _ r).trans j'.symm,(congrArg _ s).trans y.symm,?_,?_⟩
      · rw [g]; exact u
      · rw [g]; exact slice_move z b e
      rw [g]; exact ground_move z c e
    rw [slice_fix z b e,ground_fix z c e]
    exact ⟨l,t,r,s,b,c⟩

def Needed (n m : ℕ) (a b p q : O) :=
  ∀ w : List ℕ, SortedBelow m w → n + w.length = m →
    b ≤ product z w a → q < ground z w p

theorem needed_iff (x₀ : a ∈ (I) n) (x₁ : b ∈ (I) m)
    (y₀ : p ∈ (K) n) (y₁ : q ∈ (K) m) :
    Needed z n m a b p q ↔ ∀ w, b ≤ product z w a → q < ground z w p := by
  refine ⟨?_,fun h w _ _ => h w⟩
  intro h w t
  obtain ⟨l,r,u,v,s,c⟩ := sorted_levels z x₀ y₀ w
  rcases lt_trichotomy (n+l.length) m with e|e|e
  · exact ((slice_lt z s x₁ e).not_ge t).elim
  · subst m
    exact (h l r rfl (t.trans_eq u)).trans_eq v.symm
  exact y₁.2.trans_le (((kappa_strictMono A z).monotone e).trans c.1)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.sorted_levels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.needed_iff
