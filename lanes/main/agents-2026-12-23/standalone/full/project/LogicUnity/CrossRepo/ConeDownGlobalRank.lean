-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownGlobalRank; 42 of 307 lines, cut by cut.py.
-- Author: Codex (note A-R1787, which presents the file).
import LogicUnity.CrossRepo.ConeDownGlobalPaths

/-! # ConeDownGlobalRank

1 of the 32 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownGlobal:
`inner_zero_path`.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobal

open Ordinal

open O6Gain2 (E ep plus pow big)

open O10Gain2 (dy)

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

open LogicUnity.CrossRepo.DotConeOwnerComposition

open LogicUnity.CrossRepo.ConeDownCrossLevelBridge

open scoped Ordinal Cardinal

/-- The branch equality in `evalStage_algsK_i_zero`, before taking a stage. -/
theorem inner_zero_path {k : ℕ} (r : Answers (sig k)) (x : Tree (sig k)) (d : Tree (sig (k + 1))) :
    Path (push r x) ((innerAlgK k).i d (weaken x)) ((algsK (k + 1)).i d .z) := by
  have hi : (algsK (k + 1)).i d .z =
      .ask (newSlot (sig k)) fun z => (innerAlgK k).i d ((canonEnv (k + 1)).R.liftReply (newSlot (sig k)) z) := by
    change ((canonEnv (k + 1)).R.alg (newSlot (sig k))).i d .z = _
    rw [Ready.alg]
    simp only [reqAlgs, foldReqI]
    congr 1
    funext z
    have hform : (canonEnv (k + 1)).G.form (newSlot (sig k)) = (canonEnv k).o :=
      Config.form_new (canonEnv k).G (canonEnv k).o _
    simp only [innerAlgK, boundedAlgs]
    split
    · rename_i h1
      split
      · rfl
      · rename_i j _ _ h2 _
        rw [hform] at h1
        cases h1.symm.trans h2
    · rename_i j1 h1
      split
      · rename_i h2 _
        rw [hform] at h1
        cases h1.symm.trans h2
      · rename_i j2 _ _ h2 _
        rw [hform] at h1
        cases Option.some.inj (h1.symm.trans h2)
        rfl
  have hlift : (canonEnv (k + 1)).R.liftReply (newSlot (sig k)) (cast (newSlot_get (sig k)).symm x) = weaken x := by
    change (if h : (newSlot (sig k)).val < (sig k).length then _ else weaken (cast (castSlotNew _ h) _)) = _
    have hnot : ¬ (newSlot (sig k)).val < (sig k).length := by simp [newSlot]
    rw [dif_neg hnot]
    congr 1
    apply eq_of_heq
    exact (cast_heq _ _).trans (cast_heq _ _)
  rw [hi]
  have h := Path.ask (r := push r x) (newSlot (sig k))
    (fun a => (innerAlgK k).i d ((canonEnv (k + 1)).R.liftReply (newSlot (sig k)) a))
  rw [push_new] at h
  rw [← hlift]
  exact h

end LogicUnity.CrossRepo.ConeDownGlobal
