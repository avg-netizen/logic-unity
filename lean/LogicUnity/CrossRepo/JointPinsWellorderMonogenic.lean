import LogicUnity.CrossRepo.JointPinsWellorderThreshold

/-!
# The comparison can hold with no square root in the algebra

Restrict the arrow sort to application terms in the distinguished
generator. Every observable action used by the inequalities stays
unchanged. Every critical point of a term lies at or above the
initial critical point, which precludes a square root.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


variable [WellFoundedLT α] (B : EmbeddingAlgebra.{v,w} α) (J : B.A)

def generated : EmbeddingAlgebra α where
  A := Set.range (term B J)
  app a b := ⟨B.app a.val b.val,by
    obtain ⟨p,h⟩ := a.prop
    obtain ⟨q,k⟩ := b.prop
    exact ⟨.dot p q,by rw [term,h,k]⟩⟩
  act a := B.act a.val
  crit a := B.crit a.val
  ld _ _ _ := Subtype.ext (B.ld ..)
  act_strictMono _ := B.act_strictMono _
  crit_lt _ := B.crit_lt _
  crit_fix _ := B.crit_fix _
  crit_app _ _ := B.crit_app _ _
  act_app _ _ := B.act_app _ _

def main : (generated B J).A := ⟨J,.gen,rfl⟩

theorem same_term (p : LTerm) :
    (term (generated B J) (main B J) p).val = term B J p := by
  induction p with
  | gen => rfl
  | dot p q ih ik =>
    exact congrArg₂ B.app ih ik

theorem generated_onto : Function.Surjective (term (generated B J) (main B J)) := by
  intro a
  obtain ⟨p,h⟩ := a.prop
  exact ⟨p,Subtype.ext ((same_term B J p).trans h)⟩

theorem no_root (g : (generated B J).A) : (generated B J).app g g ≠ main B J := by
  intro t
  obtain ⟨p,rfl⟩ := generated_onto B J g
  let E := generated B J
  let a := main B J
  let b := term E a p
  have u : E.crit a ≤ E.crit b := kappa_term E a p 0
  have w : E.crit b < E.crit (E.app b b) := (E.crit_lt b).trans_eq (E.crit_app b b).symm
  exact (u.trans_lt w).ne (congrArg E.crit t.symm)

theorem same_actions : actions (generated B J) (main B J) = actions B J := by
  funext i
  unfold actions
  rw [←u_eval,←u_eval]
  exact congrArg B.act (same_term B J (uL i))

def packTerm : LTerm → ℕ
  | .gen => 0
  | .dot p q => Nat.pair (packTerm p) (packTerm q) + 1

theorem packTerm_injective : Function.Injective packTerm := by
  intro p q
  induction p generalizing q with
  | gen => cases q <;> simp [packTerm]
  | dot p r ih ik =>
    cases q with
    | gen => simp [packTerm]
    | dot q s =>
      intro h
      have u := Nat.pair_eq_pair.mp (Nat.succ.inj (show Nat.pair _ _ + 1 = Nat.pair _ _ + 1 from h))
      exact congrArg₂ LTerm.dot (ih u.1) (ik u.2)

theorem countable : Countable (generated B J).A := by
  haveI : Countable LTerm := packTerm_injective.countable
  exact (generated_onto B J).countable

def WithoutRoots : Prop :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (J : B.A),
    Countable B.A ∧ Function.Surjective (term B J) ∧
    (∀ g, B.app g g ≠ J) ∧ Solvable (actions B J)

theorem critical_without_roots : Critical ↔ WithoutRoots := by
  constructor
  · intro h
    obtain ⟨α,l,w,B,J,c⟩ := critical_iff.mp h
    exact ⟨α,l,w,generated B J,main B J,countable B J,generated_onto B J,no_root B J,
      (same_actions B J).symm ▸ c⟩
  rintro ⟨α,l,w,B,J,_,_,_,h⟩
  exact h.critical

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.generated_onto
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.same_actions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.no_root
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.critical_without_roots
