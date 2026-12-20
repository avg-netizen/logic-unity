import LogicUnity.CrossRepo.JointPinsWellorderLocal

/-!
# One common divisor at a time gives the entire ω iteration

At step n take any square root of J dividing the current arrow.
The quotient is the next arrow. The required self-application index
is forced, up to agreement on critical observations.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

variable [WellFoundedLT α] {B : EmbeddingAlgebra.{v,w} α}
variable {J g : B.A}

open Observation

def DividesOne (B : EmbeddingAlgebra α) (J : B.A) :=
  ∀ a : B.A, ∃ g b, B.app g g = J ∧ B.app g b = a

def SelfTower (B : EmbeddingAlgebra α) (r : ℕ → B.A) :=
  ∀ n, Agree B (r n) (B.app (uWord B (r (n+1)) n) (r (n+1)))

theorem DividesOne.tower (d : DividesOne B J) :
    ∃ r : ℕ → B.A, r 0 = J ∧ SelfTower B r := by
  choose g b s a using d
  let r : ℕ → B.A := Nat.rec J (fun _ x => b x)
  have q (n : ℕ) : B.app (g (r n)) (r (n+1)) = r n := a _
  have t (n : ℕ) (h : Agree B (uWord B (r n) n) J) :
      Agree B (uWord B (r (n+1)) n) (g (r n)) := by
    apply Agree.cancel (g:=g (r n))
    rw [←s (r n)] at h
    rw [← u_eval,←term_left,u_eval,q]
    exact h
  have p (n : ℕ) : Agree B (uWord B (r n) n) J := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      rw [←Products.Abstract.jj (r (n+1)) (le_refl n)]
      exact (t n ih).square.trans (by rw [s]; exact fun _ => rfl)
  refine ⟨r,rfl,fun n => ?_⟩
  exact (((t n (p n)).right (r (n+1))).trans (by rw [q]; exact fun _ => rfl)).symm

namespace SelfTower
variable {r : ℕ → B.A} (h : SelfTower B r)
include h

theorem carry (n : ℕ) (t : LTerm) :
    B.crit (term B (r n) t) =
      B.act (uWord B (r (n+1)) n) (B.crit (term B (r (n+1)) t)) := by
  rw [((h n).terms t).point,term_left,B.crit_app]

theorem carry_probe (n : ℕ) (t : LTerm) :
    probe B (uWord B (r n) n) (term B (r n) t) =
      B.act (uWord B (r (n+1)) n)
        (probe B (uWord B (r (n+1)) n) (term B (r (n+1)) t)) := by
  have w := h.carry n (.dot (.dot (uL n) t) (uL n))
  simp only [term,u_eval,B.crit_app] at w
  exact w

theorem total : FTotal := by
  by_contra! u
  unfold FTotal at u
  push Not at u
  obtain ⟨k,e⟩ := u
  have top (a : B.A) (i : ℕ) : gamma B a i ≤ kappa B a k :=
    le_of_not_gt fun t => (u_test B a k i).mpr t (e i)
  let p (n : ℕ) := probe B (uWord B (r (k+n)) (k+n)) (term B (r (k+n)) (RootCover.running k n))
  have d (n : ℕ) : p (n+1) < p n := by
    exact (RootCover.tick (RootCover.running_low (top (r (k+n+1))) n)).trans_eq
      (h.carry_probe (k+n) _).symm
  exact (wellFounded_iff_isEmpty_descending_chain.mp wellFounded_lt).false ⟨p,d⟩

end SelfTower

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.DividesOne.tower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.SelfTower.carry_probe
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.SelfTower.total
