-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownJointStackHeight; 37 of 90 lines, cut by cut.py.
-- Author: Codex (note A-R1789, which presents the file).
import LogicUnity.CrossRepo.ConeDownCrossLevelBridge
import LogicUnity.CrossRepo.ConeDownJointStackBound
import LogicUnity.CrossRepo.ConeDownOpusObstruction
import LogicUnity.CrossRepo.ConeUpBuchholzBound

/-! # ConeDownJointStackHeight

8 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownJointStack:
`Estimate`, `stack_sup`.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack

open Ordinal

open O6Gain2 (E ep plus pow big)

open ConeBuchholzNCardinal

open scoped Ordinal Cardinal

variable {N i j k : ℕ} {a b u v x y : O}

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

open DotBuchholzReference (level index)

open DotConeCompactRank (height fundamentalTree Bheight)

open DotConeOwnerComposition

open ConeDownCrossLevelBridge (pendingK evalM evalM_zero_level evalM_pendingK_mono)

open ConeDownOpusObstruction (Down L H)

theorem tree_pending (m : ℕ) :
    fundamentalTree m = pendingK 0 (2^(m+1)-1) .z := by
  have p : 0 < 2^(m+1) := Nat.two_pow_pos _
  unfold fundamentalTree DotConeCompactRank.compactTree
  rw [show 2^(m+1) = 2^(m+1)-1+1 by omega]
  rw [Nat.add_sub_cancel]
  rfl

theorem pending_le {n m : ℕ} (h : n < 2^(m+1)) :
    height (pendingK 0 n .z) ≤ H m := by
  have e := evalM_pendingK_mono 0 (show n ≤ 2^(m+1)-1 by omega) .z
  rw [←tree_pending,evalM_zero_level,evalM_zero_level] at e
  exact e

def Estimate : Prop :=
  ∀ N : ℕ, 0 < N → nestN N 0 (capN N) ≤ height (pendingK 0 (2*N+1) .z)

variable (hyp : Estimate)

include hyp

theorem bracket {n m : ℕ} (h : n+2 ≤ 2^m) :
    L n < nestN (n+1) 0 (capN (n+1)) ∧
    nestN (n+1) 0 (capN (n+1)) ≤ H m ∧ H m < L (2^(m+1)+1) :=
  ⟨index_lt_nestN n,(hyp _ (Nat.zero_lt_succ _)).trans
    (pending_le (by rw [pow_succ];omega)),ConeUpBuchholzBound.fundamentalTree_height_lt_index_level m⟩

theorem cuts (n : ℕ) : L n < H (n+1) := by
  have e := bracket hyp (n:=n) (m:=n+1) (show n+1 < 2^(n+1) from Nat.lt_two_pow_self)
  exact e.1.trans_le e.2.1

theorem down : Down :=
  ConeDownOpusObstruction.down_iff_all_levels.mpr fun n => ⟨n+1,cuts hyp n⟩

theorem exact_height : Bheight = DotBuchholzReference.O :=
  le_antisymm ConeUpBuchholzBound.Bheight_le_O (down hyp)

theorem stack_sup :
    (⨆ n : ℕ, nestN (n+1) 0 (capN (n+1))) = DotBuchholzReference.O := by
  apply le_antisymm
  · rw [←exact_height hyp]
    apply Ordinal.iSup_le
    intro n
    have e := bracket hyp (n:=n) (m:=n+1) (show n+1 < 2^(n+1) from Nat.lt_two_pow_self)
    exact e.2.1.trans (Ordinal.le_iSup H (n+1))
  · rw [DotBuchholzReference.level_sup]
    exact Ordinal.iSup_le (fun n => (index_lt_nestN n).le.trans
      (Ordinal.le_iSup (fun r => nestN (r+1) 0 (capN (r+1))) n))

end LogicUnity.CrossRepo.ConeDownJointStack
