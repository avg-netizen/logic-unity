import LogicUnity.CrossRepo.DotWitnessForwardTableCert
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace LogicUnity.CrossRepo.DotWitnessForwardFloorSmall
open Proofs.III25 LogicUnity.CrossRepo.DotWitnessForwardTableCert
def tab : Table := #[
#[],
#[2,12,14,16,18,28,30,32],
#[3,12,15,16,19,28,31,32],
#[4,8,12,16,20,24,28,32],
#[5,6,7,8,13,14,15,16,21,22,23,24,29,30,31,32],
#[6,24,30,32],
#[7,24,31,32],
#[8,16,24,32],
#[9,10,11,12,13,14,15,16,25,26,27,28,29,30,31,32],
#[10,28,30,32],
#[11,28,31,32],
#[12,16,28,32],
#[13,14,15,16,29,30,31,32],
#[14,16,30,32],
#[15,16,31,32],
#[16,32],
#[17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],
#[18,28,30,32],
#[19,28,31,32],
#[20,24,28,32],
#[21,22,23,24,29,30,31,32],
#[22,24,30,32],
#[23,24,31,32],
#[24,32],
#[25,26,27,28,29,30,31,32],
#[26,28,30,32],
#[27,28,31,32],
#[28,32],
#[29,30,31,32],
#[30,32],
#[31,32],
#[32],
#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]]

theorem cert : Cert 32 tab := check_sound (by decide : check 32 tab = true)

theorem actual (a b : ℕ) (ap : 0<a) (an : a≤32) (bp : 0<b) (bn : b≤32) :
    value 32 a b = lookup tab a b := (lookup_exact cert ap an bp bn).symm

theorem floor_obstruction :
    value 32 1 1 = 2 ∧ value 32 1 2 = 12 ∧
    (∀ j : Fin 32, value 32 1 (j.val+1) ≤ 6 → value 32 1 (j.val+1) ≤ 2) ∧
    value 32 6 12 = 32 ∧ value 32 2 12 ≠ 32 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [actual]; all_goals decide
  · rw [actual]; all_goals decide
  · intro j
    rw [actual 1 (j.val+1) (by decide) (by decide) (by omega) (by omega)]
    revert j
    decide
  · rw [actual]; all_goals decide
  · rw [actual]; all_goals decide

#print axioms cert
#print axioms floor_obstruction
end LogicUnity.CrossRepo.DotWitnessForwardFloorSmall
