import LogicUnity.CrossRepo.RoadRankBDecide
import LogicUnity.CrossRepo.GeminiRankWidthW
import LogicUnity.CrossRepo.GeminiRankWidthThreshold
import LogicUnity.CrossRepo.GeminiRankWidthFiveCompression
import LogicUnity.CrossRepo.GeminiWitnessForwardContest
import LogicUnity.CrossRepo.GeminiClosureIPosStages
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootEpsZetaNames
import LogicUnity.CrossRepo.GeminiCrossRootNamesBridge
import LogicUnity.CrossRepo.GeminiCrossRootCompareGap
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
import LogicUnity.CrossRepo.RoadMixedLeastSix
import LogicUnity.CrossRepo.RoadRecoverOne
import LogicUnity.CrossRepo.RoadRecoverApplyFactors
import LogicUnity.CrossRepo.GeminiMeasBothOmega
import LogicUnity.CrossRepo.GeminiTrackALimitExact
import LogicUnity.CrossRepo.GeminiTrackALimitExact2
import LogicUnity.CrossRepo.RoadCrossRootMainTrackStatement
import LogicUnity.CrossRepo.RoadCrossRootMainPlainAleProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainClaProof
/-! Scratch of `open-targets`: the target sentences of the page `OPEN-TARGETS.md` against the definitions. Nothing new; it only unfolds and combines. -/
set_option autoImplicit false
namespace OpenTargets
open LogicUnity LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo

section Rank
open RawBLPWellFormed BOPath.Projection
/-- RANK (W), as on the page. -/
theorem w_target : (∃ n, RoadRankB.Reaches n) ↔ ∃ n, ∀ x < stableSup, ∃ P a, Valid P ∧ (∀ r ∈ P, r.1.length ≤ n) ∧ HasRankRaw P a ∧ x < a := Iff.rfl
end Rank

section Witness
open AppDyadicCritical RealizeCompletion
open RoadmapFront (MinimalChart exact_front)
/-- WITNESSES (F), as on the page. -/
theorem f_target (H : Leveled) : DyadicTests.Universal H ↔
    ∀ (P : Pat) (k : ℕ), Step P k → ∀ xs, MinimalChart P xs → MinimalChart (target P k) (forward H P k xs) := by
  simp only [DyadicTests.Universal, exact_front]
end Witness

section Closure
open SubtleOmega SubtleReflection ReflectionCompletion ImageCore ImageCoreStageOne
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (reg : Reg Ω)
/-- CLOSURE on I, as on the page: copies below S that fix the points below S. -/
theorem i_target : stageOneI reg = leastCoreI reg ↔ ∀ F : Finset Ω, ∃ f, Copy (stageOneI reg) F f ∧ ∀ x ∈ F, f x < stageOneI reg :=
  ⟨fun e => (show CoreI (stageOneI reg) from e ▸ (leastCoreI_spec reg).2.2.1),fun c => le_antisymm (stageOneI_le_leastCoreI reg) ((leastCoreI_spec reg).2.2.2.2 _ c)⟩
end Closure

section Cross
open RawBLPWellFormed RoadCrossRoot RoadCrossRoot.Open RoadCrossRoot.Comp RoadCrossRoot.Calc.Gen
/-- `STATE.md`, line 12, calls it open whether the comparison of `compare_ranks` halts on all pairs of `OrdC` or `OrdA`. It does not: a tape of `OrdC` (so of `OrdA`) is not comparable even with itself, and `compare_ranks` halts exactly on the pairs `Comparable`. -/
theorem state_line : OrdC GeminiCrossRootCompareGap.badC ∧ Wide.OrdA GeminiCrossRootCompareGap.badC ∧ ∀ Q, ¬ Comparable GeminiCrossRootCompareGap.badC Q := by
  refine ⟨GeminiCrossRootCompareGap.badC_ordC, Wide.OrdC.toA GeminiCrossRootCompareGap.badC_ordC, fun Q c => ?_⟩
  obtain ⟨k, h⟩ := cmpJ_where.mpr c
  rw [(GeminiCrossRootCompareGap.cmpJ_none_badC k Q).1] at h
  cases h
#check @compare_ranks
#check @GeminiCrossRootNamesBridge.namesC_iff_comparesOn
#check @GeminiCrossRootNamesBridge.mainQuestion_iff_comparesOn
#print GeminiCrossRootNamesBridge.ComparesOn
/-- The three open questions, from the strongest to the weakest. -/
theorem chain : (MainQuestion → NamesA) ∧ (NamesA → NamesC) := ⟨main_namesA, namesA_namesC⟩
end Cross

section Mixed
/-- MIXED-MINIMA has a Lean name, for the base ε only and with total F as a hypothesis inside. -/
example : Prop := MainBench.MixedLeast
#check @MainBench.mixedLeast_iff
/-- The tape without a least chart has four rows. -/
example : RealizeTapePointwise.Counter.tape.length = 4 := by decide
/-- The seed has eight rows. -/
example : BOGainLimit.gainLimit.length = 8 := by decide
#check @RealizeTapePointwise.Counter.no_least
end Mixed

#check @RoadCrossRoot.Open.NamesBy
#check @GeminiRankWidthFiveCompression.coreBound_lt_narrowSup_five
#check @RoadCrossRoot.Compose.EpsZeta.namesC_of_zetaOm_gap
#check @RoadCrossRoot.Compose.EpsZeta.names_tabW
#check @RoadRecover.one_invariant
#check @RoadRecover.app_observes_iff
#check @RoadRecover.reduced_observes
#check @RoadRecover.cross_rank
#check @GeminiMeasBothOmega.compile_iff_nat
#check @GeminiTrackALimitExact2.counterexample_lower_bound
#check @GeminiTrackALimitExact.exact_iff_primitive_care
#check @MainTrack.four_same_iff
#check @RoadMixedLeastSix.gain_six
#check @PlainMeas.two_kappas
#check @PlainMeas.limit_compare_theta
#print axioms w_target
#print axioms f_target
#print axioms i_target
#print axioms state_line
#print axioms chain
end OpenTargets
