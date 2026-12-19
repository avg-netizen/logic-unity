import LogicUnity.CrossRepo.RealizeReplicaCodes

/-! # A single periodic map compares every finite expansion -/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a n r t : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}

theorem Band.pull (h : Band a r t f) (x : ℕ) (e : a+r ≤ x) :
    f x = f (x-r) + t := by
  have z := h.slide (x-r) (by omega)
  rwa [Nat.sub_add_cancel (by omega : r ≤ x)] at z

namespace Carries

variable (h : Carries P.length Q.length f T S)
    (p : 0 < a) (b : a ≤ P.length)
    (band : Band a (P.length+1-a) (Q.length+1-f a) f)

include h p b in
theorem cut : 0 < f a ∧ f a ≤ Q.length := by
  have l := h.mono.monotone (show 1 ≤ a from p)
  have u := h.mono (show a < P.length+1 by omega)
  rw [h.low] at l
  rw [h.top] at u
  exact ⟨l,Nat.le_of_lt_succ u⟩

include h p b band
theorem double (w : Code) :
    Carries (P.length+(P.length+1-a)) (Q.length+(Q.length+1-f a)) f
      (RealizeQiTrace.round P T a w) (RealizeQiTrace.round Q S (f a) w) := by
  obtain ⟨q,c⟩ := h.cut p b
  let r := P.length+1-a
  let t := Q.length+1-f a
  change Band a r t f at band
  have ar : a+r = P.length+1 := by unfold r;omega
  have ft : f a+t = Q.length+1 := by unfold t;omega
  have top := h.top
  have high {x : ℕ} (l : x ≤ P.length) : f x ≤ Q.length :=
    Nat.le_of_lt_succ ((h.mono (Nat.lt_succ_of_le l)).trans_eq h.top)
  refine ⟨h.mono,h.low,?_,round_length h.len p b w,round_length h.len' q c w,?_,?_⟩
  · change f (P.length+r+1) = Q.length+t+1
    rw [show P.length+r+1=P.length+1+r by omega,band.slide _ (by omega),top]
    omega
  · intro x e
    change x ≤ P.length+r+1 at e
    by_cases l : x ≤ P.length+1
    · rw [(prefix_round h.len _ _).2 _ l,
        (prefix_round h.len' _ _).2 _ ((h.mono.monotone l).trans_eq top),h.point x l]
    have z := band.pull x (by omega)
    have j : a < x-r := by omega
    have k : x-r ≤ P.length+1 := by omega
    have m := new_point h.len p b w j k
    rw [show x-r+(P.length+1-a)=x by unfold r at *;omega] at m
    rw [m,z,new_point h.len' q c w (h.mono j) ((h.mono.monotone k).trans_eq top),h.point _ k]
  intro x l e y u v
  change x ≤ P.length+r at e
  by_cases lt : x ≤ P.length
  · have t1 := (h.mono.monotone (show x+1 ≤ P.length+1 by omega)).trans_eq top
    rw [old_word h.len p b w lt,old_word h.len' q c w (by omega : y ≤ Q.length)]
    exact h.words x l lt y u v
  have j : a ≤ x-r := by omega
  have k : x-r ≤ P.length := by omega
  rw [band.pull x (by omega)] at u
  rw [band.pull (x+1) (by omega),show x+1-r = x-r+1 by omega] at v
  have lt1 := h.mono.monotone j
  have lt2 := (h.mono.monotone (show x-r+1 ≤ P.length+1 by omega)).trans_eq top
  have w1 := new_word h.len p b w j k
  have w2 := new_word h.len' q c w (show f a ≤ y-t by omega) (by omega)
  rw [show x-r+(P.length+1-a)=x by unfold r at *;omega] at w1
  rw [show y-t+(Q.length+1-f a)=y by change y-t+t=y;omega] at w2
  rw [w1,w2,h.words (x-r) (by omega) k (y-t) (by omega) (by omega)]

theorem expand_all (v : Valid P) (u : Valid Q) {X Y : Pat}
    (x : Eiter a n P = some X) (y : Eiter (f a) n Q = some Y) (J : Code) (k : ℕ) :
    Carries X.length Y.length f (expand a J n k P T) (expand (f a) J n k Q S) := by
  induction n generalizing P Q T S k with
  | zero =>
    have e : P = X := Option.some.inj x
    have d : Q = Y := Option.some.inj y
    subst X Y
    exact h
  | succ n ih =>
    obtain ⟨q,c⟩ := h.cut p b
    obtain ⟨M,o,w,l⟩ := estep_total v p b
    obtain ⟨N,s,z,d⟩ := estep_total u q c
    rw [Eiter,o,Option.bind_some] at x
    rw [Eiter,s,Option.bind_some] at y
    rw [RealizeQiTrace.expand.eq_2,o,RealizeQiTrace.expand.eq_2 (f a) J,s]
    dsimp only
    have h1 := h.double p b band (J.app (lining k))
    rw [←l,←d] at h1
    have h2 := band.twice
    rw [show P.length+1-a+(P.length+1-a) = M.length+1-a by omega,
        show Q.length+1-f a+(Q.length+1-f a) = N.length+1-f a by omega] at h2
    exact ih h1 (by omega) h2 w z x y (k+1)

end Carries

end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.Band.pull
#print axioms LogicUnity.CrossRepo.RealizeReplica.Carries.cut
#print axioms LogicUnity.CrossRepo.RealizeReplica.Carries.double
#print axioms LogicUnity.CrossRepo.RealizeReplica.Carries.expand_all
