import LogicUnity.CrossRepo.JointPinsWellorderBinaryValues

/-!
# Removing the identity labels

At depth h the left edge uses orbital label N + h. An assignment
starting below the Nth critical point stays below the corresponding
critical point at every vertex. Hence all these left edges act by
the identity along the assignment.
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


namespace Binary

variable {c : Word → Bool} {p : Word → α} {R : Problem} {r : ℕ}
variable {N : ℕ}

def OrbitTree (f : ℕ → α → α) (N : ℕ) (c : Word → Bool) (p : Word → α) :=
  (∀ w, p (false :: w) ≤ f (N+w.length) (p w)) ∧ Right f c p

theorem FitsTree.orbit (t : FitsTree f c p) (h : ∀ k a, a ≤ f k a) (N : ℕ) :
    OrbitTree f N c p :=
  ⟨fun w => (t.1 w).trans (h _ _),t.2⟩

theorem OrbitTree.low (t : OrbitTree f N c p) (b : ℕ → α) (s : StrictMono b)
    (v : ∀ k n a, a < b n → f k a < b (n+1)) (m : p [] < b N) (w : Word) :
    p w < b (N+w.length) := by
  induction w with
  | nil => exact m
  | cons j w ih =>
    rw [List.length_cons,←Nat.add_assoc]
    cases j
    · exact (t.1 w).trans_lt (v _ _ _ ih)
    have l := t.2 w
    split at l
    · exact l.trans (ih.trans (s (Nat.lt_succ_self _)))
    exact l.trans_lt (v _ _ _ ih)

theorem OrbitTree.fixed (t : OrbitTree f N c p) (b : ℕ → α) (s : StrictMono b)
    (v : ∀ k n a, a < b n → f k a < b (n+1))
    (u : ∀ n a, a < b n → f n a = a) (m : p [] < b N) : FitsTree f c p :=
  ⟨fun w => (t.1 w).trans_eq (u _ _ (t.low b s v m w)),t.2⟩

variable [WellFoundedLT α] (B : EmbeddingAlgebra.{v,w} α) (J : B.A)
local notation "U" => actions B J
local notation "κ" => kappa B J

theorem step_bound (k n : ℕ) (a : α) (h : a < κ n) : (U) k a < κ (n+1) := by
  have r := B.act_strictMono (uWord B J k) h
  rw [orbit_shift] at r
  refine r.trans_le ((kappa_strictMono B J).monotone ?_)
  split <;> omega

theorem step_fix (n : ℕ) (a : α) (h : a < κ n) : (U) n a = a :=
  B.crit_fix _ _ (by rw [crit_uWord]; exact h)

theorem orbit_fixed (m : p [] < κ N) (t : OrbitTree U N c p) : FitsTree U c p :=
  t.fixed _ (kappa_strictMono B J) (step_bound B J) (step_fix B J) m

theorem tail_fixed (m : p [] < κ (N+1)) (t : OrbitTree (tail U) N c p) :
    FitsTree (tail U) c p :=
  t.fixed (fun n => κ (n+1)) (fun _ _ l => kappa_strictMono B J (Nat.succ_lt_succ l))
    (fun k n => step_bound B J (k+1) (n+1)) (fun n => step_fix B J (n+1)) m

end Binary

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.OrbitTree.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.orbit_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Binary.tail_fixed
