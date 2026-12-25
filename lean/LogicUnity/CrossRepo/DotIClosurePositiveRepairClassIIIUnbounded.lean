import LogicUnity.CrossRepo.DotIClosurePositiveRepairFullUnboundedCoreFailure
import LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {p q r a b x y z d c:Ω}
variable {l n:ℕ} {W:List Ω} {F:Finset Ω}

include reg in
theorem positive_step_of_finite_cap_cores_after_cut
    (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (Ac:PosCoreI a) (ab:a≤b)
    (C:PosCovers b S) (cap:∀ p,a<p→p<b→PosCoreI p→∃ n,Cap reg n p) :
    PosCovers (stepUp reg b) S := by
  classical
  by_contra! fail
  unfold PosCovers at fail
  push Not at fail
  obtain ⟨F,H⟩:=fail
  have Bad:PositiveDenied reg b F:=fun f J L=>by
    obtain ⟨x,hx,Z⟩:=H f J
    exact (L _ hx).not_ge Z
  obtain ⟨p,ap,pb,P,wide⟩:=first_positive_failure_requires_unbounded_core reg small N A Ac ab C Bad
  obtain ⟨n,H⟩:=cap _ ap pb P
  obtain ⟨y,Y⟩:=wide n
  exact H _ Y

/-- Actual global Class III partition improved: if the predecessor
of the earliest positive failure is NONCORE, an UNBOUNDED-WIDTH core
must lie strictly between the last cut and that predecessor.
The entire independent noncore gain obstruction has been
absorbed into the old-core crossing class. -/
theorem classIII_core_failure_or_unbounded_between (N:¬PosCoreI S) :
    ∃ a b,LastCut a S∧a≤b∧b<S∧PosCovers b S∧¬PosCovers (stepUp reg b) S∧
      (PosCoreI b∨∃ p,a<p∧p<b∧PosCoreI p∧∀ n,∃ y,Width reg (n+1) p y) := by
  classical
  open GeminiClosureIPosCoreLastCut in
  obtain ⟨_,a,A,_,af,fpf,pfS⟩:=classIII_lastCut_and_failParam_order reg N
  open GeminiClosureIPosCoreLastCut in
  obtain ⟨b,B,C,_,_⟩:=exists_covBy_posFailParam reg N
  have ab:a≤b:=B.le_of_lt (af.trans_le fpf)
  have bs:b<S:=B.1.trans pfS
  have eq:stepUp reg b=GeminiClosureIPosCoreLastCut.posFailParam reg N:=
    (le_of_not_gt fun H=>(cov_step reg b).2 B.1 H).antisymm
      (le_of_not_gt fun H=>B.2 (cov_step reg b).1 H)
  have fail:¬PosCovers (stepUp reg b) S:=eq.symm ▸
    GeminiClosureIPosCoreLastCut.not_posCovers_posFailParam reg N
  refine ⟨a,b,A,ab,bs,C,fail,?_⟩
  by_cases P:PosCoreI b
  · exact .inl P
  right
  by_contra! no
  exact fail (positive_step_of_finite_cap_cores_after_cut reg
    (((next_spec reg (Iio_botI_countable reg)).2.2.1).mono (Set.Iio_subset_Iio bs.le)) P A.cut (A.positive reg) ab C
    (fun p ap pb Cp=>by
      have H:=no p ap pb Cp
      exact H))

#print axioms positive_step_of_finite_cap_cores_after_cut
#print axioms classIII_core_failure_or_unbounded_between
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
