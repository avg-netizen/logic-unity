import LogicUnity.CrossRepo.JointPinsWellorderSquare

/-!
# An iterable sequence of self-applications forces total Laver F

This argument starts on an arbitrary well-ordered embedding algebra.
If F fails at k, every later transition acts by the top row in every
finite table. The words obtained by repeatedly transporting and then
multiplying on the right by the generator therefore read as the
successive integers. They stay active at every moving cap. Their
probes give a strict descent in the self-application limit.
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

namespace RootCover

def running (k : ℕ) : ℕ → LTerm
  | 0 => .gen
  | n+1 => advance (k+n) (running k n)

theorem running_read {k : ℕ} (h : ∀ i, gamma B J i ≤ kappa B J k)
    (n i : ℕ) (u : n+1 < 2^i) : evalL i (running k n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have top : evalL i (uL (k+n)) = 2^i := by
      rw [at_top B J,u_eval,crit_uWord]
      exact (h i).trans ((kappa_strictMono B J).monotone (Nat.le_add_right _ _))
    change Proofs.III25.value (2^i)
      (Proofs.III25.value (2^i) (evalL i (uL (k+n))) (evalL i (running k n))) 1 = n+1+1
    rw [top,ih (by omega),(Proofs.III25.value_source _).top (by omega) (by omega),
      (Proofs.III25.value_source _).first (by omega) (by omega)]

theorem running_low {k : ℕ} (h : ∀ i, gamma B J i ≤ kappa B J k) (n : ℕ) :
    B.crit (term B J (running k n)) < kappa B J (k+n) := by
  have u : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  suffices B.crit (term B J (running k n)) < gamma B J (n+1) from
    this.trans_le ((h _).trans ((kappa_strictMono B J).monotone (Nat.le_add_right _ _)))
  exact lt_of_not_ge fun v => u.ne ((running_read h n (n+1) u).symm.trans ((at_top B J _ _).mpr v))

theorem tick {m : ℕ} {t : LTerm} (u : B.crit (term B J t) < kappa B J m) :
    probe B (uWord B J (m+1)) (term B J (advance m t)) <
      B.act (uWord B J m) (probe B (uWord B J m) (term B J t)) := by
  let a := uWord B J m
  let p := term B J t
  have eq : uWord B J (m+1) = B.app a a := (Products.Abstract.jj J le_rfl).symm
  have nxt : B.crit (B.app a a) = kappa B J (m+1) := eq.symm ▸ crit_uWord B J (m+1)
  have prev : B.crit a = kappa B J m := crit_uWord B J m
  have up : B.crit (B.app a p) < B.act a (B.crit a) := by
    rw [B.crit_app,prev]
    exact B.act_strictMono _ u
  have high : B.act a (B.crit a) ≤ kappa B (B.app a p) m := by
    rw [kappa_app,prev]
    exact (B.act_strictMono _).monotone (kappa_term B J t m)
  have w := cross_below up _ high
  rw [←B.crit_app] at w
  have l : B.crit a < B.crit (B.app a a) := by
    rw [prev,nxt]
    exact kappa_lt_succ B J m
  have v : B.act J (B.crit a) ≤ B.crit (B.app a a) := by rw [prev,nxt]; exact le_rfl
  rw [eq,advance,term,term,term,u_eval]
  refine (probe_down l v w).trans_eq ?_
  rw [probe,probe,←B.ld,B.crit_app,B.act_app]

theorem total_of_noBad (h : ∀ m p, ¬ Bad B J m p) : FTotal := by
  rw [cofinal_iff B J]
  intro k
  by_contra! b
  refine h k (fun n => probe B (uWord B J (k+n)) (term B J (running k n))) ?_
  intro n
  exact tick (running_low b n)

theorem total (c : RootCover B J) : FTotal := total_of_noBad c.noBad

theorem leveled (c : RootCover B J) : Leveled := leveled_of_F c.total

end RootCover

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.running_read
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.running_low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.tick
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.total_of_noBad
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.leveled
