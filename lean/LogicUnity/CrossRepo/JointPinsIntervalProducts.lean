import LogicUnity.CrossRepo.JointPinsIntervalWords

/-!
# Returning products of interval words

Intervals can share their left endpoint, lie in order, or be nested
with a strictly later start on the left. The one-step boundary case
uses a separate generator identity.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge RealizeQiSource
namespace Intervals
universe u v
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {B : EmbeddingAlgebra X}
  (z : B.A) {a b c d i q : ℕ}
local notation "ax" => kappa B z
local notation "J" => uWord B z

theorem far (h : a < b) (l : b ≤ c) (k : c < d) :
    B.app (W z a b) (W z c d) = W z (c+1) (d+1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ k) with e|e
    · subst d
      rw [one,one,subsequent z h l]
    rw [advance z e,B.ld,subsequent z h (by omega : b ≤ c+1),ih e,
      ←advance z (by omega : c+1 < d+1)]

theorem diagonal (h : a < b) :
    B.app (W z a b) (W z a b) = J b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst b
      rw [one,Products.Abstract.jj z le_rfl]
    rw [advance z e,←B.ld,ih e,Products.Abstract.jj z (by omega : a+1 ≤ b)]

theorem equal_start (h : a < b) (k : b ≤ d) :
    B.app (W z a b) (W z a d) = W z b (d+1) := by
  induction d,k using Nat.le_induction with
  | base => rw [one,diagonal z h]
  | succ d k ih =>
    rw [←insert z (h.trans_le k) le_rfl,B.ld,subsequent z h k,ih,
      insert z (by omega : b < d+1) le_rfl]

theorem nested (h : a < b) (l : c < a) (k : b ≤ d) :
    B.app (W z a b) (W z c d) = W z c (d+1) := by
  induction b generalizing d with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst b
      rw [one,insert z l (by omega : a ≤ d)]
    rcases d with _|d
    · omega
    rw [advance z e,←insert z (by omega : c < a+1) (by omega : a+1 ≤ d),←B.ld,
      ih e (by omega),insert z (by omega : c < a+1) (by omega : a+1 ≤ d+1)]

theorem expose (h : a < b) :
    B.app (Products.Abstract.prev z a) (W z a (b+1)) = W z (a+2) (b+2) := by
  rw [←two,equal_start z (by omega : a < a+2) (by omega : a+2 ≤ b+1)]

theorem unique_action (h : a < b) (x y : X) :
    B.act (Products.Abstract.prev z a) y =
      B.act (W z (a+2) (b+2)) (B.act (Products.Abstract.prev z a) x) ↔
        y = B.act (W z a (b+1)) x := by
  rw [←expose z h,B.act_app,(B.act_strictMono _).injective.eq_iff]

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.far
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.diagonal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.equal_start
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.nested
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.expose
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.unique_action
