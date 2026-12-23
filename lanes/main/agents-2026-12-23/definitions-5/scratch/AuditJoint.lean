import LogicUnity.CrossRepo.RoadCrossRootPlainRunJointProof
open LogicUnity.CrossRepo.RoadCrossRoot.Plain LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainJoint LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMain
open scoped Ordinal
open Ordinal
#print axioms jointResults
/-- Ranks on both sides of ε_(ω^ω) occur: 0, C, C+C. So neither clause of `JointArith` is empty. -/
example : RankZ 0 ∧ RankZ C ∧ RankZ (C+C) ∧ ¬ RankZ (C*C) :=
  ⟨(jointRanks.1 0).mpr ⟨[],⟨List.Pairwise.nil,fun _ h => (List.not_mem_nil h).elim,rfl⟩,fun _ h => (List.not_mem_nil h).elim⟩,jointRanks.2.1,jointArith.1 _ _ jointRanks.2.1 jointRanks.2.1,jointRanks.2.2⟩
