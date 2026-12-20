import LogicUnity.CrossRepo.JointPinsProductAbstract
import LogicUnity.CrossRepo.JointPinsProductLD

/-!
# Words with prescribed first and second seed indices

The first two jump lengths give exactly the two translated families.
Every interior generator gives the same next word.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge RealizeQiSource
namespace Intervals
universe u v
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {B : EmbeddingAlgebra X}
  (z : B.A) {a b c d i q : ℕ}
local notation "ax" => kappa B z
local notation "J" => uWord B z


def W (a b : ℕ) := (B.app (J (a+1)))^[b-(a+1)] (J a)

theorem one (a : ℕ) : W z a (a+1) = J a := by simp [W]

theorem two (a : ℕ) : W z a (a+2) = Products.Abstract.prev z a := by
  rw [W,show a+2-(a+1)=1 by omega]
  rfl

theorem advance (h : a < b) :
    W z a (b+1) = B.app (J (a+1)) (W z a b) := by
  rw [W,show b+1-(a+1)=b-(a+1)+1 by omega,Function.iterate_succ_apply']
  rfl

theorem insert (l : a < i) (u : i ≤ b) :
    B.app (J i) (W z a b) = W z a (b+1) := by
  induction b generalizing i with
  | zero => omega
  | succ b ih =>
    by_cases h : i = a+1
    · subst i
      exact (advance z (by omega : a < b+1)).symm
    rcases i with _|i
    · omega
    have e := Products.Abstract.jj z (show a+1 ≤ i by omega)
    calc
      _ = B.app (B.app (J (a+1)) (J i)) (B.app (J (a+1)) (W z a b)) := by
            rw [e,←advance z (show a < b by omega)]
      _ = _ := by rw [←B.ld,ih (by omega) (by omega),←advance z (by omega : a < b+1)]

theorem prior (l : i ≤ a) (u : a < b) :
    B.app (J i) (W z a b) = W z (a+1) (b+1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ u) with e|e
    · subst b
      rw [one,one,Products.Abstract.jj z l]
    rw [advance z e,B.ld,Products.Abstract.jj z (by omega : i ≤ a+1),ih e,
      ←advance z (by omega : a+1 < b+1)]

theorem subsequent (h : a < b) (l : b ≤ i) :
    B.app (W z a b) (J i) = J (i+1) := by
  induction b generalizing i with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst b
      rw [one,Products.Abstract.jj z (by omega : a ≤ i)]
    rcases i with _|i
    · omega
    have k := Products.Abstract.jj z (show a+1 ≤ i by omega)
    calc
      _ = B.app (B.app (J (a+1)) (W z a b)) (B.app (J (a+1)) (J i)) := by
            rw [k,←advance z e]
      _ = _ := by rw [←B.ld,ih e (by omega),Products.Abstract.jj z (by omega : a+1 ≤ i+1)]

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.two
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.advance
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.insert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.prior
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.subsequent
