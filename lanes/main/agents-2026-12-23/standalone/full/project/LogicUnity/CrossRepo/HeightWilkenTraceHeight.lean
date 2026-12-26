-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceHeight; 17 of 86 lines, cut by cut.py.
-- Author: Codex (note A-R1819, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenPatternLower
import LogicUnity.CrossRepo.HeightWilkenTracePointed
import LogicUnity.CrossRepo.HeightWilkenTraceSlots

/-! # HeightWilkenTraceHeight

6 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`C_eq_O`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal

open HeightWilkenPattern (O)

open scoped Ordinal

variable {a b c d x y : O}

open Alexander313.Carlson (coreBound)

open HeightChainReachUpsilon (coreBound_eq_iSup_chainValue)

open RnChainVeblenCube (chainValue)

open Wilken2021 (oneInf stdΩ Ladder)

open DotWilkenHeight (towerID)

open HeightWilkenPattern (W_le_C)

open ConeDownJointStack (nestN nestN_lt_of_hull genHull_natMul_baseN nestN_bounds bound_cap)

open ConeBuchholzNCardinal (capN)

open LogicUnity.TrackA.Raw

theorem chain_le_diagram (n : ℕ) :
    chainValue (n+2) ≤ diagramSize (n+2) (bound (n+2)) := by
  obtain ⟨f,m,h⟩ := interval n
  exact diagram_bound _ _ f m h

theorem chain_lt_ceiling (n : ℕ) :
    chainValue (n+2) < ceiling (n+2) (3*n+8) 0 := by
  have b : bound (n+2) < ceiling (n+2) (n+2+2) 0 := ceiling_step ..
  have g := diagram_ceiling (show 0 < n+2 by omega) b (n+2)
  rw [show n+2+2+(n+2)+(n+2) = 3*n+8 by omega] at g
  exact (chain_le_diagram n).trans_lt g

theorem chain_lt_W (n : ℕ) : chainValue (n+2) < oneInf stdΩ :=
  (chain_lt_ceiling n).trans (ceiling_small ..)

theorem C_le_W : coreBound ≤ oneInf stdΩ := by
  rw [coreBound_eq_iSup_chainValue]
  exact Ordinal.iSup_le fun n => (chain_lt_W n).le

theorem C_eq_W : coreBound = oneInf stdΩ := le_antisymm C_le_W W_le_C

theorem C_eq_O : coreBound = DotBuchholzReference.O := C_eq_W.trans ConeWilkenUpper.W_eq_O

end LogicUnity.CrossRepo.HeightWilkenTrace
