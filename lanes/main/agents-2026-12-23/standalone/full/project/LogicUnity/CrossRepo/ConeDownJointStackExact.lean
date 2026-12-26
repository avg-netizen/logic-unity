-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownJointStackExact; 3 of 73 lines, cut by cut.py.
-- Author: Codex (note A-R1800, which presents the file).
import LogicUnity.CrossRepo.ConeDownGlobalDescent
import LogicUnity.CrossRepo.ConeDownJointStackHeight

/-! # ConeDownJointStackExact

2 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownJointStack:
`stack_eq`.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack

open Ordinal

open O6Gain2 (E ep plus pow big)

open ConeBuchholzNCardinal

open ConeDownUniformLower (mem_fsN_exists psiN_mono)

open scoped Ordinal Cardinal

variable {N i j k : ℕ} {a b u v x y : O}

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

open DotBuchholzReference (level index)

open DotConeCompactRank (height fundamentalTree Bheight)

open DotConeOwnerComposition

open ConeDownCrossLevelBridge (pendingK evalM evalM_zero_level evalM_pendingK_mono)

open ConeDownOpusObstruction (Down L H)

theorem estimate : Estimate := ConeDownGlobalUniform.height_bound

theorem stack_eq :
    (⨆ n : ℕ, nestN (n+1) 0 (capN (n+1))) = DotBuchholzReference.O := stack_sup estimate

end LogicUnity.CrossRepo.ConeDownJointStack
