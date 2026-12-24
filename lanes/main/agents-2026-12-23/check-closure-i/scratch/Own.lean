import LogicUnity.CrossRepo.GeminiClosureIPosStages
import LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut
import LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds
import LogicUnity.CrossRepo.GeminiClosureIObstructions
/-! Second reading of four modules on S = K. Scratch, no module: the target written out, and what the four modules leave, put together from their theorems and ours. -/
namespace LogicUnity.CrossRepo.CheckClosureI
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreEscapeBandAndSignedLimit ImageCoreJumpThresholdAndReachCut
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg

/-- **The target written out**: every finite set has a signed copy below S that fixes its points below S. -/
theorem target : S = K ↔ ∀ F : Finset Ω, ∃ f, Copy S F f ∧ ∀ x ∈ F, f x < S :=
  ⟨fun e => (show CoreI S from e ▸ (leastCoreI_spec reg).2.2.1),fun c => le_antisymm (stageOneI_le_leastCoreI reg) ((leastCoreI_spec reg).2.2.2.2 _ c)⟩

/-- **The same with positive copies is necessary**; class III is the case where it fails, so there S = K is false. -/
theorem needs_positive (e : S = K) : PosCoreI S := posCoreI_of_coreI ((target reg).mp e)

/-- The four modules define the same threshold and the same failing parameter. -/
theorem same_jump : GeminiClosureIPosStages.stageJump reg = GeminiClosureIPosCoreLastCut.stageJump reg ∧
    GeminiClosureIPosStages.stageJump reg = GeminiClosureIReplyMatrixBounds.stageJump reg ∧
    GeminiClosureIPosStages.stageJump reg = GeminiClosureIObstructions.stageJump reg := ⟨rfl,rfl,rfl⟩

/-- **What is left**, in two disjoint cases. First: cuts are cofinal below S, S is a positive core, some z < S has its next positive stage at S or later, and there is a matrix. Second: there is a last cut and the obstruction of `signed_gap_exact`, unchanged. -/
theorem left_over : S < K ↔ (CutLimit S ∧ PosCoreI S ∧ (∃ z < S, S ≤ posNext z) ∧ InteriorObstruction reg) ∨ ((∃ a, LastCut a S) ∧ LastObstruction reg) := by
  constructor
  · intro h
    rcases (signed_gap_exact reg).mp h with i | l
    · obtain ⟨p,j⟩ := GeminiClosureIPosStages.InteriorObstruction.stageJump_lt reg i
      obtain ⟨_,_,_,_,_,_,_,_,m⟩ := id i
      exact .inl ⟨m.test.cofinal.limit reg m.test.room,p,(GeminiClosureIPosStages.stageJump_lt_iff reg).mp j,i⟩
    · obtain ⟨a,_,_,_,_,_,_,s,_⟩ := id l
      exact .inr ⟨⟨a,s⟩,l⟩
  · rintro (⟨-,-,-,i⟩ | ⟨-,l⟩)
    · exact (signed_gap_exact reg).mpr (.inl i)
    · exact (signed_gap_exact reg).mpr (.inr l)

/-- The two cases exclude each other. -/
theorem disjoint (c : CutLimit S) : ¬ ∃ a, LastCut a S := by
  rintro ⟨a,s⟩
  obtain ⟨q,h,l,k⟩ := c {a} (by simpa using s.lt)
  exact (s.greatest q k h).not_gt (l a (Finset.mem_singleton_self a))

/-- **Dot's case lies in the second**: if S is no positive core there is a last cut, and the first case is impossible. -/
theorem class_three (n : ¬PosCoreI S) : (∃ a, LastCut a S) ∧ ¬CutLimit S ∧ ¬InteriorObstruction reg ∧ S < K := by
  obtain ⟨a,b,_,d,_⟩ := GeminiClosureIObstructions.classIII_global_partition reg n
  exact ⟨d,a,b,(GeminiClosureIPosStages.not_posCoreI_implies_lastObstruction reg n).2.1⟩
end LogicUnity.CrossRepo.CheckClosureI
open LogicUnity.CrossRepo
#print axioms CheckClosureI.target
#print axioms CheckClosureI.needs_positive
#print axioms CheckClosureI.same_jump
#print axioms CheckClosureI.left_over
#print axioms CheckClosureI.disjoint
#print axioms CheckClosureI.class_three
#print axioms GeminiClosureIPosStages.stageOneI_posStage_classification
#print axioms GeminiClosureIPosCoreLastCut.cutLimit_stageOneI_eq_leastCoreI_iff_active_heads
#print axioms GeminiClosureIReplyMatrixBounds.replyMatrix_noncore_ceiling
#print axioms GeminiClosureIObstructions.replyCutoff_succ_or_limit
