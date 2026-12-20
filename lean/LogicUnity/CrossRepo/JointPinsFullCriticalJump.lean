import LogicUnity.CrossRepo.JointPinsFullTracks
import LogicUnity.CrossRepo.RealizeLimitJumps

/-!
# Moving between any two dyadic critical points

The single left-associated word of length 2^j - 2^i has critical
point γᵢ and sends it to γⱼ. The proof applies to every pointed
embedding algebra. It needs neither F-total nor composition.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  {B : EmbeddingAlgebra.{v,w} X} (z : B.A) {i j m n : ℕ}
local notation "g" => gamma B z

def jump (i j : ℕ) := num B z (2^j - 2^i)

theorem power_lt (l : i < j) : (2:ℕ)^i < 2^j :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr l

theorem cut (l : i < j) : B.crit (jump (B:=B) z i j) = g i := by
  induction j, l using Nat.le_induction with
  | base =>
    unfold jump
    rw [pow_succ,show 2^i * 2 - 2^i = (2:ℕ)^i by omega]
    rfl
  | succ j l ih =>
    have h := power_lt l
    have d := wrap B z j (ladder B z j) (2^j - 2^i) (Nat.sub_pos_of_lt h) (Nat.sub_le _ _)
    change B.crit (num B z (2^j-2^i)) = g i at ih
    have a : B.crit (B.app (num B z (2^j)) (num B z (2^j-2^i))) = g i := by
      rw [B.crit_app,ih]
      exact B.crit_fix _ _ (strict B z l)
    unfold jump
    rw [pow_succ,show 2^j * 2 - 2^i = (2:ℕ)^j+(2^j-2^i) by omega]
    exact (d.crit (.inr (a.trans_le (strict B z l).le))).trans a

theorem sends (l : i < j) : B.act (jump (B:=B) z i j) (g i) = g j := by
  have h := power_lt l
  let a := 2^j - 2^i
  have ap : 0 < a := by unfold a;omega
  have b : a + 2^i = 2^j := Nat.sub_add_cancel h.le
  have e := table_mul B z (2^(j+1)) (strict B z (Nat.lt_succ_self j))
    a (2^i) ap ((Nat.sub_le _ _).trans (power_lt (Nat.lt_succ_self j)).le)
      (Nat.two_pow_pos _) (h.trans (power_lt (Nat.lt_succ_self j))).le
  rw [RealizeLaverLimit.lower_half_run ap b (Nat.two_pow_pos _) le_rfl,b] at e
  have c := e.crit (.inr le_rfl)
  rw [B.crit_app] at c
  exact c

theorem all_pairs (l : i < j) :
    ∃ t : LTerm, B.crit (term B z t) = g i ∧ B.act (term B z t) (g i) = g j :=
  ⟨shiftWord (2^j - 2^i - 1),cut z l,sends z l⟩


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.cut
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.sends
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.all_pairs
