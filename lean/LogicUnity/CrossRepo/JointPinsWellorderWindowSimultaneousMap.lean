import LogicUnity.CrossRepo.JointPinsWellorderWindowColor

/-!
# All upper bounds at once on a global projection

Take the pointwise least of all normalized global projections
strict on the prescribed countable set. A bound at one point
comes from the projection chosen for that point. The resulting
single function is below the identity after applying J at
every ordinal in the rank.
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

def Available (S : Set O) (a : O) := {b | ∃ f, Normalized z f ∧ StrictMonoOn f S ∧ f a = b}

theorem available_below (h : Bounds.Solvable act) (c : S.Countable) (a : O) :
    ∃ b ∈ Available z S a, (j) b ≤ a := by
  rcases (le_upper z a).eq_or_lt with e|e
  · have t := (Horizon.index_strict z.val (before_after (ho:=ho) (ceil a)))
    obtain ⟨f,u,m,r⟩ := normal_map z h c (e.trans_lt t)
    have l : f a ≤ ceil a := le_of_not_gt (fun v => r.not_ge (after_le v))
    exact ⟨_,⟨_,u,m,rfl⟩,((Horizon.index_strict z.val).monotone l).trans_eq e.symm⟩
  obtain ⟨f,u,m,r⟩ := normal_map z h c e
  exact ⟨_,⟨_,u,m,rfl⟩,(under z r).le⟩

theorem simultaneous_map (h : Bounds.Solvable act) (c : S.Countable) :
    ∃ f, Normalized z f ∧ StrictMonoOn f S ∧ ∀ a, (j) (f a) ≤ a := by
  have e (a) : (Available z S a).Nonempty := by
    obtain ⟨b,u,_⟩ := available_below z h c a
    exact ⟨b,u⟩
  let f := fun a => wellFounded_lt.min (Available z S a) (e a)
  have r (a) : f a ∈ Available z S a := wellFounded_lt.min_mem _ _
  have l {a b} (t : b ∈ Available z S a) : f a ≤ b := wellFounded_lt.min_le t
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro a b v
    obtain ⟨g,u,m,w⟩ := r b
    exact (l ⟨g,u,m,rfl⟩).trans ((u.monotone v).trans_eq w)
  · intro k a
    obtain ⟨g,u,m,w⟩ := r a
    rw [←w]
    exact (l ⟨g,u,m,rfl⟩).trans (u.moves _ _)
  · intro n
    obtain ⟨g,u,_,w⟩ := r (κ (n+1))
    exact w.symm.trans (u.critical _)
  · intro a u b v t
    obtain ⟨g,r',m,w⟩ := r b
    exact (l ⟨g,r',m,rfl⟩).trans_lt ((m u v t).trans_eq w)
  intro a
  obtain ⟨b,u,m⟩ := available_below z h c a
  exact ((Horizon.index_strict z.val).monotone (l u)).trans m

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.available_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.simultaneous_map
