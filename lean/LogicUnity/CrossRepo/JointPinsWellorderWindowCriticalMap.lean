import LogicUnity.CrossRepo.JointPinsWellorderWindowGlobalTest

/-!
# Global maps may be normalized on every critical point

Strict growth along the critical orbit forces the lower bound
for each shifted critical value. Adding the countable orbit to
the prescribed support imposes the matching upper bounds.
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

structure Normalized (f : O → O) : Prop extends Projection z f where
  critical : ∀ n, f (κ (n+1)) = κ n

theorem next_critical (t : k ≤ n) : (U) k (κ n) = κ (n+1) := by
  change (A).act (D k) (κ n) = _
  rw [orbit_shift,if_neg (not_lt_of_ge t)]

theorem critical_lower (h : Projection z f) (t : f (κ (n+1)) < f (κ (n+2))) :
    κ n ≤ f (κ (n+1)) := by
  by_contra! b
  have v := h.moves n (κ (n+1))
  rw [next_critical z (le_refl _)] at v
  exact t.not_ge (v.trans_eq ((A).crit_fix _ _ (b.trans_eq (crit_uWord _ _ _).symm)))

theorem normal_map (h : Bounds.Solvable act) (s : S.Countable) (t : p < (j) d) :
    ∃ f, Normalized z f ∧ StrictMonoOn f S ∧ f p < d := by
  obtain ⟨T,a,b,c⟩ := support z ((((s.union (Set.countable_range (κ))).insert p).insert d).insert
    ((j) d))
  obtain ⟨f,v,w,r⟩ := h _ a
  have e : p ∈ T := b (.inr (.inr (.inl rfl)))
  have l : d ∈ T := b (.inr (.inl rfl))
  have u : (j) d ∈ T := b (.inl rfl)
  have m : S ⊆ T := fun _ k => b (.inr (.inr (.inr (.inl k))))
  have y (n) : κ n ∈ T := b (.inr (.inr (.inr (.inr (Set.mem_range_self n)))))
  have g := c.extend z v.monotoneOn r
  have q : StrictMonoOn (extendAt f T) T := by
    intro x x' y y' h
    rw [c.eq z v.monotoneOn x',c.eq z v.monotoneOn y']
    exact v x' y' h
  refine ⟨_,⟨g,?_⟩,q.mono m,?_⟩
  · intro n
    refine le_antisymm ?_ (critical_lower z g (q (y _) (y _) (kappa_lt_succ A z _)))
    rw [c.eq z v.monotoneOn (y _)]
    exact w _ (y n)
  rw [c.eq z v.monotoneOn e]
  exact (v e u t).trans_le (w _ l)

theorem PrincipalGap.large (t : PrincipalGap z p d) : κ 1 < p := by
  have b : breadth p ≤ p := breadth_le ⟨id,fun _ w => ⟨_,w,le_rfl,w⟩⟩
  refine (t.wide.trans b).lt_of_ne ?_
  intro e
  have v : Gap z p (ceil p) := (upper_eq z t.gap).symm ▸ t.gap
  exact ((image_iff z p).mp ⟨κ 0,e⟩) v

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.critical_lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.normal_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.PrincipalGap.large
