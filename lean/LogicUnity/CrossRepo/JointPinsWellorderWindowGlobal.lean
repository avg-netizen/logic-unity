import LogicUnity.CrossRepo.JointPinsWellorderWindowUltraTest

/-!
# Extending countable comparisons to all rank ordinals

Close a cofinal countable set under forward and inverse actions.
Taking the least upper bound of the prescribed values from below
then defines a global monotone function intertwining the actions
by the required inequalities.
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

structure Projection (f : O → O) : Prop where
  monotone : Monotone f
  moves : ∀ k a, f ((U) (k+1) a) ≤ (U) k (f a)

theorem Projection.restrict (h : Projection z f) (x : ℕ → O) :
    WeakProjection z x (f ∘ x) :=
  fun k i _ e => (h.monotone e).trans (h.moves k (x i))

structure Support (S : Set O) : Prop where
  cofinal : ∀ a, ∃ s ∈ S, a ≤ s
  inverse : ∀ k, ∀ a ∈ S, back (k+1) a ∈ S
  forward : ∀ k, ∀ a ∈ S, (U) (k+1) a ∈ S

open scoped Classical

noncomputable def extendAt (f : O → O) (S : Set O) (a : O) :=
  if c : ∃ b, ∀ s ∈ S, s ≤ a → f s ≤ b then
    wellFounded_lt.min {b | ∀ s ∈ S, s ≤ a → f s ≤ b} c else a

theorem extendAt_le (t : ∀ s ∈ S, s ≤ a → f s ≤ b) : extendAt f S a ≤ b := by
  rw [extendAt,dif_pos (show ∃ b, ∀ s ∈ S, s ≤ a → f s ≤ b from ⟨_,t⟩)]
  exact wellFounded_lt.min_le (show b ∈ {b | ∀ s ∈ S, s ≤ a → f s ≤ b} from t)

theorem Support.le (t : Support z S) (m : MonotoneOn f S) (u : b ∈ S) (e : b ≤ a) :
    f b ≤ extendAt f S a := by
  obtain ⟨q,r,v⟩ := t.cofinal a
  have w : ∃ b, ∀ s ∈ S, s ≤ a → f s ≤ b :=
    ⟨f q,fun _ z' l => m z' r (l.trans v)⟩
  rw [extendAt,dif_pos w]
  exact (show ∀ s ∈ S, s ≤ a → f s ≤
    wellFounded_lt.min {b | ∀ s ∈ S, s ≤ a → f s ≤ b} w from
    wellFounded_lt.min_mem _ w) b u e

theorem Support.eq (t : Support z S) (m : MonotoneOn f S) (u : a ∈ S) :
    extendAt f S a = f a :=
  (extendAt_le (fun _ r e => m r u e)).antisymm (t.le z m u le_rfl)

theorem Support.extend (t : Support z S) (m : MonotoneOn f S)
    (v : ∀ k, ∀ a ∈ S, f ((U) (k+1) a) ≤ (U) k (f a)) : Projection z (extendAt f S) := by
  constructor
  · exact fun _ _ w => extendAt_le (fun _ r e => t.le z m r (e.trans w))
  intro k a
  apply extendAt_le
  intro b u e
  have r := t.inverse k b u
  exact (m u (t.forward _ _ r) (le_inverse z _ _)).trans ((v _ _ r).trans
    (((A).act_strictMono (D k)).monotone (t.le z m r (inverse_le z e))))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Projection.restrict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Support.eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Support.extend
