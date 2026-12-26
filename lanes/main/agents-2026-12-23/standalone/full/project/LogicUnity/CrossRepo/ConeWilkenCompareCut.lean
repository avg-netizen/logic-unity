-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenCompareCut; 9 of 42 lines, cut by cut.py.
-- Author: Codex (note A-R1805, which presents the file).
import LogicUnity.CrossRepo.ConeDownJointStackExact
import LogicUnity.CrossRepo.ConeWilkenCompareBound

/-! # ConeWilkenCompareCut

2 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenCompare:
`oneInf_le_O`.
-/

namespace LogicUnity.CrossRepo.ConeWilkenCompare

open Ordinal Wilken2021 ConeBuchholzNCardinal

open ConeDownJointStack (nestN stack_eq)

variable {Ω : ℕ → Ordinal.{0}}

theorem thetaSup_lt_cap (L : Ladder Ω) (base : Ω 0 = 1) {N : ℕ} (hN : 0 < N) :
    thetaSup Ω N 0 < nestN N 0 (capN N) :=
  thetaSup_lt_nestN (F := ⟨Ω, L, base⟩) hN

theorem oneInf_le_O (L : Ladder Ω) (base : Ω 0 = 1) :
    oneInf Ω ≤ DotBuchholzReference.O := by
  rw [← stack_eq]
  apply Ordinal.iSup_le
  intro n
  exact (thetaSup_lt_cap L base (Nat.zero_lt_succ n)).le.trans (Ordinal.le_iSup _ n)

end LogicUnity.CrossRepo.ConeWilkenCompare
