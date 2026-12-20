import LogicUnity.CrossRepo.JointPinsWellorderWindowGlobal

/-!
# One global map strict on an arbitrary countable set

The graph formulation gives global monotonicity and every
action inequality throughout the rank at once. Only strictness
on the selected set and the one requested bound are local.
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

theorem support (h : S.Countable) : ∃ T : Set O, T.Countable ∧ S ⊆ T ∧ Support z T := by
  let Y : RootCover.SmallSet O := ⟨S ∪ Set.range (κ),h.union (Set.countable_range _)⟩
  let m : ℕ → O → O := fun k =>
    if k%2 = 0 then back (k/2+1) else (U) (k/2+1)
  let T := Solvable.close m Y
  refine ⟨T.val,T.prop,fun _ w => Solvable.inside (.inl w),⟨?_,?_,?_⟩⟩
  · intro a
    obtain ⟨k,t⟩ := orbit_cofinal z a
    exact ⟨κ k,Solvable.inside (.inr (Set.mem_range_self _)),t.le⟩
  · intro k b r
    have t := Solvable.more (f:=m) («A»:=Y) (2*k) r
    simpa only [m,show 2*k%2 = 0 by omega,if_true,show 2*k/2 = k by omega] using t
  intro k b r
  have t := Solvable.more (f:=m) («A»:=Y) (2*k+1) r
  simpa only [m,if_neg (show ¬(2*k+1)%2 = 0 by omega),show (2*k+1)/2 = k by omega] using t

theorem global_map (h : Bounds.Solvable act) (s : S.Countable) (t : p < (j) d) :
    ∃ f, Projection z f ∧ StrictMonoOn f S ∧ f p < d := by
  obtain ⟨T,a,b,c⟩ := support z (((s.insert p).insert d).insert ((j) d))
  obtain ⟨f,v,w,r⟩ := h _ a
  have e : p ∈ T := b (.inr (.inr (.inl rfl)))
  have l : d ∈ T := b (.inr (.inl rfl))
  have u : (j) d ∈ T := b (.inl rfl)
  have m : S ⊆ T := fun _ k => b (.inr (.inr (.inr k)))
  refine ⟨_,c.extend z v.monotoneOn r,?_,?_⟩
  · intro x x' y y' q
    rw [c.eq z v.monotoneOn (m x'),c.eq z v.monotoneOn (m y')]
    exact v (m x') (m y') q
  rw [c.eq z v.monotoneOn e]
  exact (v e u t).trans_le (w _ l)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.global_map
