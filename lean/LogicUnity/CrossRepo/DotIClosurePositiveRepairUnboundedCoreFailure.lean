import LogicUnity.CrossRepo.DotIClosurePositiveRepairAugmentedCap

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

/-- The original positive loss splice, for a finite-cap old
core head whose first crest is below the fixed parameter.
Add the finite right successor band to an auxiliary support
and avoid that support when choosing the split. The split
then cannot divide the right interval at all. Left PARTNER
labels are below the parameter and stay fixed; unpaired
middle labels affect only shape. -/
theorem finite_core_loss_impossible (Q:PosCopy b F f)
    (subFG:F⊆G) (H:∀ t∈F,c≤t→c≤f t)
    (guard:FiniteGuardHull reg b F G)
    (split:SplitRow F b c (W++[q]) l)
    (head:W.head?=some p) (pb:p<b)
    (cap:Cap reg n p) (cb:crest reg p≤b)
    (cq:c≤q) (notG:c∉G)
    (L:PositiveLoss c (W++[q]) l f) : False := by
  classical
  have T:=L.1
  have len:l+1≤W.length:=by have :=split.len;simp at this;omega
  obtain ⟨z,hz,bz,zc⟩:=split.low
  have zm:z∈W:=by
    rcases List.mem_append.mp hz with h|h
    · exact h
    exact ((List.mem_singleton.mp h).symm ▸ zc).not_ge cq |>.elim
  let y:=W[l]'(by omega)
  obtain ⟨k,kn,eq,cy,ns,left,right⟩:=finite_core_crossing_data reg T len head cap cb zm bz
  have K:=guard W q p y l n split.mem T len head
    (List.getElem?_eq_getElem (by omega)) pb cap cb ⟨z,zm,bz⟩
  have yc:c≤y:=le_of_not_gt fun Y=>by
    obtain ⟨i,il,E⟩:=run_index Y (cq.trans_eq eq)
    rcases cq.eq_or_lt with e|lt
    · exact notG (e.symm ▸ subFG (split.mem q (by simp)))
    · exact notG (E ▸ K.1 (i+1) (E.trans_lt lt))
  let h:=spliceAt c id f
  have fT:Fact (W.map f++[f q]) l:=by simpa using Q.2.2 _ _ split.mem T
  have shape:ShapedFacts.Shape ((W.map h)++[h q]) l:=by
    rw [←List.map_singleton,←List.map_append]
    exact (shape_map_iff_of_strictMonoOn (positive_splice_mono Q H) split.mem).mp (fact_shape T)
  have roof:f q=h q:=(if_neg cq.not_gt).symm
  have LL (i:ℕ) (hi:i+l<W.length):f W[i]=h W[i]:=by
    have ib:=left _ hi
    have hc:W[i]<c:=ib.trans_le (by have :=split.low;obtain ⟨u,_,bu,uc⟩:=this;exact (bu.trans_lt uc).le)
    exact (Q.2.1 _ (split.mem _ (List.mem_append_left _ (List.getElem_mem _))) ib).trans (if_pos hc).symm
  have RR (i:ℕ) (hi:i+l<W.length):f W[i+l]=h W[i+l]:=by
    obtain ⟨j,jk,E⟩:=right _ hi
    have ge:c≤W[i+l]:=yc.trans ((run_ge reg y j).trans_eq E.symm)
    exact (if_neg ge.not_gt).symm
  have K:=fact_same_paired_coordinates fT shape len roof LL RR
  exact L.2 (by simpa using K)

include reg in
/-- Actual first positive failure at a noncore LIMIT
predecessor cannot be sustained by old cores of merely finite
global native width, even with no uniform finite cap across
the different heads. Both the old proper-crossing branch
and the independent terminal-gain branch now require an
old core with UNBOUNDED finite width. -/
theorem first_positive_limit_failure_requires_unbounded_core
    (small:(Set.Iio b).Countable) (N:¬PosCoreI b) (lim:∀ x,¬x⋖b)
    (A:Cut a) (Ac:PosCoreI a) (ab:a≤b)
    (C:PosCovers b S) (Bad:PositiveDenied reg b F) :
    ∃ p,a<p∧p<b∧PosCoreI p∧∀ n,∃ y,Width reg (n+1) p y := by
  classical
  obtain ⟨r,FL⟩:=reg (F:Set Ω) (Finset.finite_toSet F).countable
  obtain ⟨G,subFG,_,guard⟩:=finite_guard_hull reg (b:=b) (fun t ht=>FL t ht)
  obtain ⟨Dnc,root,U,c,W,l,p,q,v,bc,cD,notG,gap,split,hd,pc,Dq,T,loss,alt⟩:=
    actual_cap_residual_avoiding reg small N A ab C Bad subFG
  rcases alt with ⟨P,ap,pb,nsp,_⟩|⟨Np,bB,BD,lo,gain⟩
  · refine ⟨p,ap,pb,P,?_⟩
    intro n
    by_contra! cap
    have cb:crest reg p≤b:=crest_le (run_below reg pb lim)
    have FH:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=by
      refine (eventually_all_finset F).mpr fun z hz=>?_
      by_cases H:c≤z
      · have Dz:posNext b≤z:=le_of_not_gt (fun L=>(gap z (subFG hz) L).not_ge H)
        exact (v.external_at_posNext reg small cD Dz).mono fun _ J _=>J.le
      exact Eventually.of_forall (fun _ J=>(H J).elim)
    obtain ⟨f,⟨K,_⟩,H,L⟩:=((v F).and (FH.and loss)).exists
    exact finite_core_loss_impossible reg K subFG H guard split hd pb cap cb (cD.le.trans Dq) notG L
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

#print axioms finite_core_loss_impossible
#print axioms first_positive_limit_failure_requires_unbounded_core
end LogicUnity.CrossRepo.DotIClosurePositiveRepair