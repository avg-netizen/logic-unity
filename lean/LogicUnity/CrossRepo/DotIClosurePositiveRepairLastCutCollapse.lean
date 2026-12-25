import LogicUnity.CrossRepo.DotIClosurePositiveRepairCoreCrossResidual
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
/-- At an eligible noncore first positive failure, the actual
nonsparse core obstruction must lie STRICTLY ABOVE the last
positive global cut, not merely somewhere below b. Old cores
on the far side of that cut cannot generate the obstruction. -/
theorem first_positive_failure_core_above_cut
    (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (Ac:PosCoreI a) (ab:a≤b)
    (C:PosCovers b S) (Bad:PositiveDenied reg b F) :
    ∃ p,a<p∧p<b∧PosCoreI p∧¬Sparse p := by
  obtain ⟨Dnc,root,U,c,W,l,p,q,v,bc,cD,notF,gap,split,hd,pc,Dq,T,loss,alt⟩:=
    actual_cap_residual reg small N A ab C Bad
  rcases alt with ⟨P,ap,pb,nsp,_⟩|⟨Np,bB,BD,lo,gain⟩
  · exact ⟨p,ap,pb,P,nsp⟩
  obtain ⟨r,R,rp,pB,rD,p',V,m,z,pr,pb,P,nsp,hd',TV,len,zm,rz⟩:=
    actual_cap_gain_requires_core_crossing reg small Dnc Np bB (pc.trans cD)
      hd lo split.len Dq T gain
  have ap:a<p:=by
    by_contra! H
    rcases H.eq_or_lt with e|e
    · exact Np (e.symm ▸ Ac)
    exact (bound_strictly_before_core reg Np e Ac).not_ge (ab.trans bB.le)
  have ar:a<r:=lt_of_not_ge fun H=>by
    have J:Reach r p:=(global_reach_iff reg R.1).mpr ⟨rp.le,pB⟩
    exact R.1 (core_of_reach_core (J.trim H ap.le) Ac)
  have ap':a<p':=lt_of_not_ge fun H=>by
    rcases H.eq_or_lt with e|e
    · exact nsp (e.symm ▸ A.sparse)
    exact (A TV len ⟨p',List.mem_of_head? hd',e⟩ z zm).not_ge (ar.trans rz).le
  exact ⟨p',ap',pb,P,nsp⟩

include reg in
theorem positive_step_of_sparse_cores_after_cut
    (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (Ac:PosCoreI a) (ab:a≤b)
    (C:PosCovers b S) (sp:∀ p,a<p→p<b→PosCoreI p→Sparse p) :
    PosCovers (stepUp reg b) S := by
  classical
  by_contra! fail
  unfold PosCovers at fail
  push Not at fail
  obtain ⟨F,H⟩:=fail
  have Bad:PositiveDenied reg b F:=fun f J L=>by
    obtain ⟨x,hx,Z⟩:=H f J
    exact (L _ hx).not_ge Z
  obtain ⟨p,ap,pb,P,Nsp⟩:=first_positive_failure_core_above_cut reg small N A Ac ab C Bad
  exact Nsp (sp _ ap pb P)

/-- Actual global Class III partition improved: if the predecessor
of the earliest positive failure is NONCORE, a NONSPARSE core
must lie strictly between the last cut and that predecessor.
The entire independent noncore gain obstruction has been
absorbed into the old-core crossing class. -/
theorem classIII_core_failure_or_nonsparse_between (N:¬PosCoreI S) :
    ∃ a b,LastCut a S∧a≤b∧b<S∧PosCovers b S∧¬PosCovers (stepUp reg b) S∧
      (PosCoreI b∨∃ p,a<p∧p<b∧PosCoreI p∧¬Sparse p) := by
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
  exact fail (positive_step_of_sparse_cores_after_cut reg
    (((next_spec reg (Iio_botI_countable reg)).2.2.1).mono (Set.Iio_subset_Iio bs.le)) P A.cut (A.positive reg) ab C
    (fun p ap pb Cp=>no p ap pb Cp))

#print axioms first_positive_failure_core_above_cut
#print axioms positive_step_of_sparse_cores_after_cut
#print axioms classIII_core_failure_or_nonsparse_between
end LogicUnity.CrossRepo.DotIClosurePositiveRepair