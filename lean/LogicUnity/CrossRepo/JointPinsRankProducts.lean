import LogicUnity.CrossRepo.JointPinsRankDecrease

/-!
# Unbounded critical points of products in the generated algebra

Compare products with any specified critical point of a term. Every
term starting below this bound has a finite orbit crossing it, by the
abstract term estimates. Thus the strict order decrease applies at
each step as long as the critical point remains below the bound.
No cofinality of the critical sequence in the ambient rank is needed.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a b : (horizon ho).Arrow}
variable {i j d g : Set.Iio o} {x y c : Space o}

open RealizeAbstractTables LaverFBridge AppDyadicCritical LaverDoughertyJech
local notation "B" => Horizon.algebra (horizon ho)


theorem crosses (l : firstMove a < i) {n : ℕ} (p : i ≤ kappa B a n) :
    ∃ d, d < i ∧ i ≤ Horizon.index a d := by
  induction n with
  | zero => exact (l.not_ge p).elim
  | succ n ih =>
    rcases lt_or_ge (kappa B a n) i with u|u
    · exact ⟨_,u,p⟩
    exact ih u

noncomputable abbrev applied (a : (horizon ho).Arrow) (t : LTerm) : (horizon ho).Arrow :=
  RealizeAbstractTables.term B a t

theorem term_crosses (a : (horizon ho).Arrow) (t s : LTerm)
    (l : (B).crit (applied a t) < (B).crit (applied a s)) :
    ∃ d, d < (B).crit (applied a s) ∧ (B).crit (applied a s) ≤ (B).act (applied a t) d :=
  crosses (a:=applied a t) l
    ((crit_bound B a s).le.trans (kappa_term B a t (RealizeAbstractTables.size s)))

noncomputable def score (a : (horizon ho).Arrow) (s t : LTerm) :=
  measureOf ((B).crit (applied a s)) (applied a t).val

theorem Strong.step (h : Strong a.val) {t s : LTerm} (u : LTerm)
    (l : (B).crit (applied a t) < (B).crit (applied a s)) :
    score a s (.dot t u) < score a s t := by
  obtain ⟨d,m,w⟩ := term_crosses a t s l
  exact Strong.decrease (a:=applied a t) (z:=applied a s) (h.term t) (h.term s)
    (applied a u) m w

theorem Strong.products (h : Strong a.val) (p : ℕ → LTerm)
    (m : ∀ n, ∃ z : LTerm, applied a (p (n+1)) = (B).app (applied a (p n)) (applied a z))
    (s : LTerm) : ∃ n, (B).crit (applied a s) ≤ (B).crit (applied a (p n)) := by
  classical
  let f := fun n => score a s (p n)
  obtain ⟨_,⟨n,rfl⟩,w⟩ := wellFounded_lt.has_min (Set.range f) (Set.range_nonempty _)
  refine ⟨n,le_of_not_gt fun t => ?_⟩
  obtain ⟨z,e⟩ := m n
  apply w _ (Set.mem_range_self (n+1))
  change score a s (p (n+1)) < score a s (p n)
  have r : score a s (p (n+1)) = score a s (.dot (p n) z) := by
    unfold score applied
    unfold applied at e
    rw [e]
    rfl
  exact r.trans_lt (h.step z t)

theorem Strong.total (h : Strong a.val) : FTotal := by
  rw [cofinal_iff B a]
  intro k
  obtain ⟨n,t⟩ := h.products shiftWord (fun _ => ⟨.gen,rfl⟩) (uL k)
  unfold applied at t
  rw [u_eval,crit_uWord] at t
  exact ⟨n+1,t.trans_lt (ladder B a (n+1) (n+1) (by omega) Nat.lt_two_pow_self)⟩

include ho in
theorem rank_total (e : RankEmbedding o) (h : MovesObject e) : FTotal :=
  Strong.total (a:=baseArrow ho e h) (rank_strong ho e)

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.term_crosses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.products
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.rank_total
