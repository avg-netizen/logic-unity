import LogicUnity.CrossRepo.JointPinsRankDiagonal

/-!
# Rank existence for every valid Qi pattern from pure membership

The derived ultrafilter is a normal measure on the ordinals below
the first moved ordinal. This supplies the existing homogeneous chart
theorem without a separate measure assumption.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "κ" => firstMove a
local notation "K" => levels o (firstMove a)
local notation "D" => Set.Iio (firstMove a)

open SubtleOmega LogicUnity.TrackA.Raw

theorem Strong.countable (h : Strong a.val) (H : ℕ → Set (D))
    (b : ∀ i, H i ∈ h.ultra) : (⋂ i, H i) ∈ h.ultra := by
  classical
  let w : D := ⟨⟨ω,h.above_omega.trans (κ).prop⟩,h.above_omega⟩
  let e := fun i : ℕ => (⟨⟨i,(natCast_lt_omega0 i).trans w.val.prop⟩,
    (natCast_lt_omega0 i).trans h.above_omega⟩ : D)
  have z : Function.Injective e := by
    intro i j t
    have u : (i : Ordinal.{u}) = j := congrArg (fun x : D => x.val.val) t
    exact_mod_cast u
  let G := Function.extend e H (fun _ => Set.univ)
  have m (i) : G i ∈ h.ultra := by
    by_cases r : ∃ n, e n = i
    · obtain ⟨n,rfl⟩ := r
      rw [show G (e n) = H n from z.extend_apply _ _ _]
      exact b n
    rw [show G i = Set.univ from Function.extend_apply' _ _ _ r]
    exact Filter.univ_mem
  apply Filter.mem_of_superset (h.ultra.inter_mem (h.tail w) (h.diag G m))
  intro x t
  apply Set.mem_iInter.mpr
  intro n
  have l : e n < w := natCast_lt_omega0 n
  have u : x ∈ G (e n) := t.2 _ (l.trans t.1)
  rw [show G (e n) = H n from z.extend_apply _ _ _] at u
  exact u

noncomputable def Strong.normal (h : Strong a.val) : NormalMeasure (D) where
  U := h.ultra
  tail := h.tail
  countable := h.countable
  diag := h.diag

variable (ho : IsSuccPrelimit o) (e : RankEmbedding o) (h : MovesObject e)

noncomputable def rank_measure :
    NormalMeasure (Set.Iio (firstMove (baseArrow ho e h))) :=
  Strong.normal (a:=baseArrow ho e h) (rank_strong ho e)

include ho e h in
theorem rank_all (P : LogicUnity.TrackA.Raw.Pat) (v : RawBLPWellFormed.Valid P) :
    RawMacroLeaves.Ranked P :=
  ranked_of_normalMeasure (rank_measure ho e h) P v


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.countable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.normal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_measure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_all
