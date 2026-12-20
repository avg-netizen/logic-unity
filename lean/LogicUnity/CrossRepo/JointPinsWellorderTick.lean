import LogicUnity.CrossRepo.JointPinsWellorderPack

/-!
# One fresh final coordinate deducts one unit of depth

All observations are at the critical point of the empty root over
X + ω. Adding a fresh final coordinate keeps the depth there exactly,
by the terminal row theorem. Multiplying by the new root then deducts
one. The probe strictly decreases during this combined operation.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


open AppMovingObserver

noncomputable def orbitIndex (F : Finset X) (n : ℕ) :=
  sig L (uL (F.card+n))

theorem orbit_move {i j : ℕ} (h : i ≤ j) :
    action L (uL i) (sig L (uL j)) = sig L (uL (j+1)) := by
  rw [←address_nat L,←address_nat L,← moves_nat,←crit_uWord,←crit_uWord,
    ←(initial L).crit_app,Products.Abstract.jj _ h]

omit [LinearOrder X] in
theorem end_depth (F : Finset X) (n : ℕ) (t : LTerm) :
    depthAt (orbitIndex L F (n+1)) (.dot (uL (F.card+n)) t) =
      depthAt (orbitIndex L F n) t := by
  have e := reverse_observer_critical_cap L (uL (F.card+n)) t
  dsimp only at e
  rw [orbit_move L le_rfl] at e
  exact e

theorem spin_one {t : LTerm} {m d : ℕ} (h : depthAt m t = d+1) :
    depthAt m (.dot t .gen) = d := by
  have l : evalL m t < 2^m := by unfold depthAt at h;omega
  change 2^m - Proofs.III25.value (2^m) (evalL m t) 1 = d
  rw [(Proofs.III25.value_source _).first (evalL_range m t).1 l]
  unfold depthAt at h
  omega

variable {s : Finset (X ⊕ₗ ℕ) → B.A} (v : Roots B s)
variable {n d : ℕ}

def ExactDepth (B : EmbeddingAlgebra α) (s : Finset (X ⊕ₗ ℕ) → B.A)
    (F : Finset X) (n : ℕ) (a : B.A) (d : ℕ) :=
  ∃ t, a = term B (padded s n F) t ∧ depthAt (orbitIndex L F n) t = d

include v

theorem threshold (F : Finset X) (n : ℕ) :
    B.crit (s ∅) = gamma B (padded s n F) (orbitIndex L F n) := by
  rw [v.ceiling (endSupport F n),end_card,address L]
  rfl

theorem ExactDepth.active (e : ExactDepth L B s F n a d) (u : 0 < d) :
    B.crit a < B.crit (s ∅) := by
  obtain ⟨t,rfl,b⟩ := e
  rw [threshold L v F n]
  exact lt_of_not_ge fun z => by
    unfold depthAt at b
    rw [(at_top _ _ _ _).mpr z,Nat.sub_self] at b
    exact u.ne b

theorem ExactDepth.tick (e : ExactDepth L B s F n a (d+1)) :
    ∃ c, ExactDepth L B s F (n+1) c d ∧ probe B (s ∅) c < probe B (s ∅) a := by
  have b := e.active L v (Nat.succ_pos _)
  obtain ⟨t,rfl,y⟩ := e
  let x := term B (padded s n F) t
  let g := padded s (n+1) F
  refine ⟨B.app x g,?_,v.fresh_drop (tip_high F n) x ⟨t,rfl⟩ b⟩
  refine ⟨.dot (.dot (uL (F.card+n)) t) .gen,?_,spin_one ((end_depth L F n t).trans y)⟩
  dsimp only [x,g]
  rw [v.end_step F n,term_left,term,term,term,u_eval]

theorem ExactDepth.lower {k : ℕ} (e : ExactDepth L B s F n a d) (l : k < d) :
    ∃ m c, ExactDepth L B s F m c k ∧ probe B (s ∅) c < probe B (s ∅) a := by
  induction d generalizing a n with
  | zero => omega
  | succ d ih =>
    obtain ⟨c,h,p⟩ := e.tick L v
    rcases (Nat.le_of_lt_succ l).eq_or_lt with u|u
    · subst k
      exact ⟨_,_,h,p⟩
    obtain ⟨m,z,w,q⟩ := ih h u
    exact ⟨m,z,w,q.trans p⟩

theorem root_probe_lt (F : Finset (X ⊕ₗ ℕ)) :
    probe B (s ∅) (s F) < kappa B (s ∅) 2 := by
  have h : B.act (s F) (B.crit (s ∅)) = kappa B (s ∅) 1 := by
    rw [← crit_uWord B (s ∅) 1,v.orbit 1 F,crit_uWord,v.ceiling F]
    rfl
  have d := B.act_strictMono (B.app (s ∅) (s F)) (B.crit_lt (s ∅))
  rw [B.act_app,h] at d
  exact d

theorem probe_above (e : ExactDepth L B s F n a d) (u : 0 < d) :
    kappa B (s ∅) 1 < probe B (s ∅) a := by
  have h := e.active L v u
  obtain ⟨t,rfl,_⟩ := e
  have m := (v.ceiling (endSupport F n)).trans_le
    (kappa_term B (padded s n F) t (endSupport F n).card)
  obtain ⟨i,l,w⟩ := orbit_cross _ h _ m
  have b := B.act_app (s ∅) (term B (padded s n F) t)
    (kappa B (term B (padded s n F) t) i)
  rw [B.crit_fix _ _ l] at b
  exact (((B.act_strictMono (s ∅)).monotone w).trans_eq b.symm).trans_lt
    (B.act_strictMono _ l)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ExactDepth.tick
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ExactDepth.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.root_probe_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.probe_above
