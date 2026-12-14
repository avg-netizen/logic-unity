import LogicUnity.CrossRepo.ForeignItemsRank
import LogicUnity.CrossRepo.ForeignSecondCopy
import LogicUnity.CrossRepo.ParamChildBlockCofinality
import LogicUnity.CrossRepo.BOTransferCeilings

/-!
The contextual finite-depth family carried by the second whole copy of the
empty child block. Its incoming Items value is the small Veblen ordinal.
-/
namespace LogicUnity.CrossRepo.ForeignItemsCalibration

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo BOGainLimit ForeignItemValue DepthHierarchy
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts
open scoped Ordinal

/-- A finite marker body acts on the foreign Items atom captured by its unit. -/
def contextual (d : ℕ) : ForeignItems.Roots :=
  .node .nil (.node .nil (.unit .omega (.mark .nil (.ofOld (bare d)))))

/-- The two surrounding ordinary nodes give precisely the double exponential. -/
theorem contextual_value (d : ℕ) :
    (contextual d).eval.val = ω^ω^(B d (action 0) smallVeblenOrdinal) := by
  simp [contextual,ForeignItems.Term.eval,ForeignItems.Term.ofOld_eval,bare_act]

def contextualRows (d : ℕ) : Pat :=
  compact 1 ++ [([3,4,8,9],1),([3,4,8,9,10],2)] ++
    CopyChild.heads [3,4,8,9] 3 10 d

theorem contextual_rows (d : ℕ) : (contextual d).rows = contextualRows d := by
  simp [contextual,ForeignItems.Term.rows,ForeignItems.Term.word,
    ForeignItems.Term.word_ofOld,Word.join,Word.empty,Word.headed,Tag.row,Tag.down,
    emptyRegs,bare_rows,contextualRows,compact,seed,pairs,BOGainLimit.pair,rooted,
    LogicUnity.Lanes.AstraA7.Resumption.rt,LogicUnity.Lanes.AstraA7.Resumption.pt,
    nodeRow,List.append_assoc]

theorem contextual_approaches :
    Approaches (fun m : ℕ => (contextual (2^m)).eval.val)
      (D ω (scale 0) 1) := by
  simp only [contextual_value]
  rw [←supB_svo]
  exact wrapped_dyadic_approaches (calibrates 0) smallVeblenOrdinal

theorem contextual_rank (d : ℕ) :
    HasRankRaw (contextualRows d) (ω^ω^(B d (action 0) smallVeblenOrdinal)) := by
  rw [←contextual_rows,←contextual_value]
  exact (contextual d).rank

/-- The actual eleven-row limit exposed by four M calls has this exact rank. -/
theorem limit_rank : HasRankRaw ForeignSecondCopy.limit (D ω (scale 0) 1) := by
  have r (d : ℕ) : HasRankRaw (ForeignSecondCopy.approximant d) (contextual d).eval.val := by
    rw [contextual_value]
    exact contextual_rank d
  rw [←contextual_approaches.2]
  exact .lim _ _ ForeignSecondCopy.limit_case
    (fun m => ForeignSecondCopy.limit_E (m+1)) (fun m => r (2^(m+1)))

theorem second_copy_lower {ρ : O} (rank : HasRankRaw ForeignSecondCopy.twoCopies ρ) :
    D ω (scale 0) 1 ≤ ρ := by
  obtain ⟨a,le,h⟩ := ForeignSecondCopy.limit_below_twoCopies rank
  exact (hasRankRaw_unique limit_rank h).trans_le le

/-- Strict copy growth puts the exposed pointer above the entire contextual
finite-depth supremum already realized in its second whole copy. -/
theorem pointer_lower {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots))) σ) :
    D ω (scale 0) 1 < σ := by
  have v : RawBLPWellFormed.Valid (ParamChildBlock.read (.nil : Roots)) := compact_valid 1
  have r := (ParamChildBlockCofinality.copy_ranked .nil v rank 2).1
  exact (second_copy_lower r).trans_lt
    (ParamChildBlockCofinality.copyRank_lt_pointer .nil v rank 2)

/-- An unconditional strict improvement to the second literal BO gain. -/
theorem depth_omega_one_lt_gain_two : D ω (scale 0) 1 < BOCutSeries.gain 2 := by
  obtain ⟨σ,le,rank⟩ := BOGainMultiplication.below_fifth 1 (compact_rank 1)
  have e : BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : Roots)) =
      BOGainMultiplication.part 1 5 := by decide
  exact (pointer_lower (e.symm ▸ rank)).trans_le le

/-- One fixed positive BO expansion realizes every rank through the new bound. -/
theorem first_child_depth_omega_one :
    ∃ P, E Named.bo 1 = some P ∧ ∀ a ≤ D ω (scale 0) 1,
      ∃ Q, RawLiteralReach.Reaches P Q ∧ HasRankRaw Q a := by
  obtain ⟨P,_,hp,_⟩ := BOStageMatchedRanks.positive_child_ranks 0
  exact ⟨P,hp,fun a ha => (BOStageMatchedRanks.exact_child_spectrum 0 hp a).mpr
    (ha.trans depth_omega_one_lt_gain_two.le)⟩

/-- The next common fixed point is strictly beyond the old square bound. -/
theorem square_lt_depth_omega_one :
    smallVeblenOrdinal * smallVeblenOrdinal < D ω (scale 0) 1 := by
  have eps := supB_epsilon (calibrates 0) smallVeblenOrdinal
  have pr := isPrincipal_mul_omega0_opow_opow (supB (action 0) smallVeblenOrdinal)
  rw [eps,eps] at pr
  rw [←supB_svo]
  exact pr (supB_expansive (calibrates 0).expansive smallVeblenOrdinal)
    (supB_expansive (calibrates 0).expansive smallVeblenOrdinal)

/-- This concrete advance still lies below the first long-depth target. -/
theorem depth_omega_one_lt_long : D ω (scale 0) 1 < longMinimum 1 := by
  obtain ⟨eps,fixed⟩ := longMinimum_one_depths.1
  have h := omega_lt_of_epsilon eps
  exact (((good_depth ω).cal (calibrates 0)).normal.strictMono
    (one_lt_omega0.trans h)).trans_eq (fixed ω h)

end LogicUnity.CrossRepo.ForeignItemsCalibration

#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.contextual_rows
#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.contextual_approaches
#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.contextual_rank
#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.limit_rank
#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.pointer_lower
#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.depth_omega_one_lt_gain_two
#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.first_child_depth_omega_one
#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.square_lt_depth_omega_one
#print axioms LogicUnity.CrossRepo.ForeignItemsCalibration.depth_omega_one_lt_long
