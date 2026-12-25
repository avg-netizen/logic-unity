import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteSpliceHull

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
variable {l n:ℕ} {W:List Ω} {F G:Finset Ω} {f:Ω→Ω}

include reg in
/-- Actual first positive failure at a noncore predecessor cannot be sustained by old cores of merely finite
global native width, even with no uniform finite cap across
the different heads. Both the old proper-crossing branch
and the independent terminal-gain branch now require an
old core with UNBOUNDED finite width. -/
theorem first_positive_failure_requires_unbounded_core
    (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (Ac:PosCoreI a) (ab:a≤b)
    (C:PosCovers b S) (Bad:PositiveDenied reg b F) :
    ∃ p,a<p∧p<b∧PosCoreI p∧∀ n,∃ y,Width reg (n+1) p y := by
  classical
  obtain ⟨G,subFG,guard⟩:=finite_splice_hull reg (b:=b) (F:=F)
  obtain ⟨Dnc,root,U,c,W,l,p,q,v,bc,cD,notG,gap,split,hd,pc,Dq,T,loss,alt⟩:=
    actual_cap_residual_avoiding reg small N A ab C Bad subFG
  rcases alt with ⟨P,ap,pb,nsp,_⟩|⟨Np,bB,BD,lo,gain⟩
  · refine ⟨p,ap,pb,P,?_⟩
    intro n
    by_contra! cap
    have FH:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=by
      refine (eventually_all_finset F).mpr fun z hz=>?_
      by_cases H:c≤z
      · have Dz:posNext b≤z:=le_of_not_gt (fun L=>(gap z (subFG hz) L).not_ge H)
        exact (v.external_at_posNext reg small cD Dz).mono fun _ J _=>J.le
      exact Eventually.of_forall (fun _ J=>(H J).elim)
    obtain ⟨f,⟨K,_⟩,H,L⟩:=((v G).and (FH.and loss)).exists
    exact finite_core_loss_rigid_impossible reg K subFG H guard split hd pb cap (cD.le.trans Dq) notG L
  obtain ⟨r,R,rp,pB,rD,p',V,m,z,pr,pb,P,nsp,hd',TV,len,zm,rz,wide⟩:=
    actual_cap_gain_requires_unbounded_crossing reg small Dnc Np bB (pc.trans cD)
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
  exact ⟨p',ap',pb,P,wide⟩

#print axioms first_positive_failure_requires_unbounded_core
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
