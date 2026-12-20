import LogicUnity.CrossRepo.JointPinsWellorderQuestion

/-!
# A one-level elementary lift implies the global comparison

Use the formula with parameter map j and any countable sequence of
rank points. At the image parameter, j itself answers the formula.
Elementarity brings the answer back down. The map on the arrow sort
is forced by ordinary bounded graph transfer.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA

universe v w
variable {κ : Type v} [LinearOrder κ] {M : Type w}

open FirstOrder FirstOrder.Language

namespace Horizon.Upper
variable {H : Horizon κ M}

variable [WellFoundedLT κ]
variable (e : Lift H) (p : Record H) (h : (e p).level ≠ p.level)

theorem on_arrows (x : Record H) : (e x).arrow = dot (extracted e p h) x.arrow := by
  apply Subtype.ext
  refine Product.unique ?_ (represented _ _)
  intro i a t
  let v := {p with level := i, obj := a}
  have u : Graph (e x) (e v) := (e.map_rel (.graph) ![x,v]).mpr t
  change H.Represents (index (extracted e p h) v.level) (raw e p v.obj) (e x).arrow.val
  rw [on_levels,raw_obj]
  exact u

theorem sequence (q : ℕ → κ) :
    ∃ (g : H.Arrow) (u : ℕ → κ),
      dot g g = extracted e p h ∧ ∀ n, index g (u n) = q n := by
  let j := extracted e p h
  let v := {p with arrow := j, seq := q}
  have t : Answers (e v) := by
    refine (answers_iff _).mpr ⟨j,q,?_,fun n => (on_seq e p h v n).symm⟩
    rw [on_arrows e p h v]
    exact represented _ _
  obtain ⟨g,u,r,w⟩ := (answers_iff v).mp (pull_answer e v t)
  exact ⟨g,u,Subtype.ext ((represented _ _).unique r),w⟩

theorem cover : RootCover (algebra H) (extracted e p h) := by
  intro S small
  rcases S.eq_empty_or_nonempty with a|a
  · subst S
    obtain ⟨g,u,r,_⟩ := sequence e p h (fun _ => p.level)
    exact ⟨g,r,Set.empty_subset _⟩
  obtain ⟨q,t⟩ := small.exists_surjective a
  obtain ⟨g,u,r,w⟩ := sequence e p h (Subtype.val ∘ q)
  refine ⟨g,r,?_⟩
  intro x v
  obtain ⟨n,d⟩ := t ⟨x,v⟩
  exact ⟨u n,(w n).trans (congrArg Subtype.val d)⟩

include h

theorem critical : Critical := (cover e p h).critical

theorem tables : Tables := (cover e p h).tables

end Horizon.Upper

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.on_arrows
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.sequence
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Horizon.Upper.tables
