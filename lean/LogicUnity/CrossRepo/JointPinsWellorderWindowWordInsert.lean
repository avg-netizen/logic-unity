import LogicUnity.CrossRepo.JointPinsWellorderWindowWordLevel

/-!
# Sorting action words by insertion

The application identity moves a smaller or equal label past
its neighbor and increases that neighbor by one. The same
insertion works simultaneously for the ground and shifted
actions, preserving both evaluated values.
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

theorem commute (h : k ≤ m) (a : O) :
    (U) k ((U) m a) = (U) (m+1) ((U) k a) := by
  have t := (A).act_app (D k) (D m) a
  rw [Products.Abstract.jj z h] at t
  exact t.symm

def SortedBelow (n : ℕ) (w : List ℕ) := w.Pairwise (· > ·) ∧ ∀ k ∈ w, k < n

theorem insert_action (a p : O) (h : SortedBelow n w) (t : k ≤ n) :
    ∃ v : List ℕ, SortedBelow (n+1) v ∧ v.length = w.length+1 ∧
      product z v a = (U) (k+1) (product z w a) ∧
      ground z v p = (U) k (ground z w p) := by
  induction w generalizing n with
  | nil =>
    exact ⟨[k],⟨by simp,by simpa using t⟩,rfl,rfl,rfl⟩
  | cons m w ih =>
    obtain ⟨u,r⟩ := List.pairwise_cons.mp h.1
    have c := h.2 m (List.mem_cons_self ..)
    rcases le_or_gt k m with e|e
    · obtain ⟨v,⟨s,b⟩,l,q,g⟩ := ih (n:=m) ⟨r,u⟩ e
      refine ⟨(m+1)::v,⟨List.pairwise_cons.mpr ⟨b,s⟩,?_⟩,?_,?_,?_⟩
      · intro i d
        rcases List.mem_cons.mp d with rfl|d
        · exact Nat.succ_lt_succ c
        exact (b _ d).trans (Nat.succ_lt_succ c)
      · simp only [List.length_cons,l]
      · rw [product,product,q,commute z (Nat.succ_le_succ e)]
      rw [ground,ground,g,commute z e]
    refine ⟨k::m::w,⟨List.pairwise_cons.mpr ⟨?_,h.1⟩,?_⟩,rfl,rfl,rfl⟩
    · intro i d
      rcases List.mem_cons.mp d with rfl|d
      · exact e
      exact (u _ d).trans e
    intro i d
    rcases List.mem_cons.mp d with rfl|d
    · exact Nat.lt_succ_of_le t
    exact Nat.lt_succ_of_lt (h.2 _ d)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.commute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.insert_action
