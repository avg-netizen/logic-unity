import LogicUnity.CrossRepo.ConeWilkenCompareBound
import LogicUnity.CrossRepo.ConeDownJointStackExact
import LogicUnity.CrossRepo.Wilken2021R2Bridge

/-!
# The Wilken supremum is bounded by Carlson's Buchholz cut

The argument applies to every Wilken ladder with Ω₀ = 1. The target
is computed in the fixed plain hierarchy on the standard cardinals.
-/

namespace LogicUnity.CrossRepo.ConeWilkenCompare
open Ordinal Wilken2021 ConeBuchholzNCardinal
open ConeDownJointStack (nestN stack_eq)

variable {Ω : ℕ → Ordinal.{0}}

theorem thetaSup_le_base (L : Ladder Ω) (base : Ω 0 = 1) {N : ℕ} (hN : 0 < N) :
    thetaSup Ω N 0 ≤ nestN N 0 (baseN N) :=
  thetaSup_le_stage (F := ⟨Ω, L, base⟩) hN

theorem thetaSup_lt_cap (L : Ladder Ω) (base : Ω 0 = 1) {N : ℕ} (hN : 0 < N) :
    thetaSup Ω N 0 < nestN N 0 (capN N) :=
  thetaSup_lt_nestN (F := ⟨Ω, L, base⟩) hN

theorem oneInf_le_O (L : Ladder Ω) (base : Ω 0 = 1) :
    oneInf Ω ≤ DotBuchholzReference.O := by
  rw [← stack_eq]
  apply Ordinal.iSup_le
  intro n
  exact (thetaSup_lt_cap L base (Nat.zero_lt_succ n)).le.trans (Ordinal.le_iSup _ n)

theorem W_le_O : oneInf stdΩ ≤ DotBuchholzReference.O :=
  oneInf_le_O stdLadder stdΩ_zero

end LogicUnity.CrossRepo.ConeWilkenCompare

#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.thetaSup_le_base
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.thetaSup_lt_cap
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.oneInf_le_O
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.W_le_O

