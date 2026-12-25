import LogicUnity.CrossRepo.DotIClosurePositiveRepairUnboundedCoreGain

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
local notation "S" => stageOneI reg
variable {a b c d p q r z x y t:Ω} {F G H:Finset Ω} {U V W:Ultrafilter (Ω→Ω)} {f g:Ω→Ω}
variable {xs:List Ω} {l:ℕ}

theorem actual_cap_residual_avoiding (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (ab:a≤b) (C:PosCovers b S) (Bad:PositiveDenied reg b F) (sub:F⊆H) :
    let D:=posNext b
    ¬PosCoreI D∧RelativeRoot D∧∃ U c W l p q,
      PositiveLimit b D U∧b<c∧c<D∧c∉H∧
      (∀ z∈H,z<D→z<c)∧SplitRow F b c (W++[q]) l∧
      W.head?=some p∧p<c∧D≤q∧Fact (W++[q]) l∧
      (∀ᶠ f in U.toFilter,PositiveLoss c (W++[q]) l f)∧
      ((PosCoreI p∧a<p∧p<b∧¬Sparse p∧
         ∀ t<p,∃ r,t<r∧r<p∧Pin r p∧PosCoreI r)∨
       (¬PosCoreI p∧b<reachBound reg p∧reachBound reg p<D∧
         (∀ z∈W,z<reachBound reg p)∧
         ∀ d<D,∃ y,d<y∧y<D∧¬Fact (W++[y]) l)) := by
  let D:=posNext b
  have ds:D≤S:=(posNext_spec reg small).2.2.1 _ C
  have bD:b<D:=(posNext_spec reg small).1.lt_of_ne (fun E=>N ((posNext_eq_iff reg small).mp E.symm))
  have N':¬PosCoreI D:=fun P=>by
    obtain ⟨f,J,L⟩:=P F
    have le:stepUp reg b≤D:=le_of_not_gt ((cov_step reg b).2 bD)
    exact Bad _ (posCopy_mono_param le J) (fun _ hz=>(L _ hz).trans_le ds)
  have R:RelativeRoot D:=(posNext_relative_root_or_core reg small).resolve_left N'
  obtain ⟨U,v⟩:=positiveLimit_iff.mp ((posNext_spec reg small).2.1)
  have vS:=v.at_larger_cap ds
  obtain ⟨c,bc,cD,gap⟩:=stage_has_room reg small N H
  have notF:c∉H:=fun J=>(lt_irrefl _ (gap c J cD))
  have high:∀ z∈F,c≤z→∀ᶠ f in U.toFilter,c≤f z:=by
    intro z hz cz
    have Dz:D≤z:=le_of_not_gt fun L=>(gap z (sub hz) L).not_ge cz
    exact (v.external_at_posNext reg small cD Dz).mono fun _ L=>L.le
  obtain ⟨xs,l,T,L⟩:=uniform_positive_error_support reg vS Bad bc (cD.trans_le ds) high
  have trueRow:Fact xs l:=(L.exists.choose_spec).1
  have len:=T.len
  have ne:xs≠[]:=by intro e;simp [e] at len
  let q:=xs.getLast ne
  let W:=xs.dropLast
  have eq:W++[q]=xs:=List.dropLast_append_getLast ne
  have Wne:W≠[]:=by
    intro e
    have n:=T.len
    rw [←eq,e] at n
    simp at n
  let p:=W.head Wne
  have hd:W.head?=some p:=List.head?_eq_some_head Wne
  have T':SplitRow F b c (W++[q]) l:=eq.symm ▸ T
  have Loss:∀ᶠ f in U.toFilter,PositiveLoss c (W++[q]) l f:=by rwa [eq]
  have trow:Fact (W++[q]) l:=eq.symm ▸ trueRow
  have hfull:xs.head?=some p:=by
    rw [←eq]
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    rw [e];simp
  have pc:p<c:=by
    obtain ⟨z,hz,_,zc⟩:=T.low
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hfull
    have pair:=T.strict
    rw [e] at pair hz
    rcases List.mem_cons.mp hz with e|e
    · exact e ▸ zc
    exact ((List.pairwise_cons.mp pair).1 _ e).trans zc
  have cq:c≤q:=by
    obtain ⟨z,hz,cz⟩:=T'.upper
    rcases List.mem_append.mp hz with e|e
    · exact cz.trans ((List.pairwise_append.mp T'.strict).2.2 z e q (by simp)).le
    · exact cz.trans_eq (List.mem_singleton.mp e)
  have Dq:D≤q:=le_of_not_gt (fun L=>(gap q (sub (T.mem _ (List.getLast_mem ne))) L).not_ge cq)
  refine ⟨N',R,U,c,W,l,p,q,v,bc,cD,notF,gap,T',hd,pc,Dq,trow,Loss,?_⟩
  by_cases P:PosCoreI p
  · have pb:p<b:=lt_of_not_ge (fun bp=>(noncore_positive_band reg small N' bp (pc.trans cD)).1 P)
    have ap:a≤p:=by
      by_contra! pa
      obtain ⟨z,hz,bz,zc⟩:=T'.low
      have zw:z∈W:=by
        rcases List.mem_append.mp hz with e|e
        · exact e
        exact ((List.mem_singleton.mp e).symm ▸ zc).not_ge cq |>.elim
      exact (A trueRow len ⟨p,List.mem_of_head? hfull,pa⟩ z (by simpa [←eq] using zw)).not_ge (ab.trans bz)
    have nsp:¬Sparse p:=by
      intro sp
      have FH:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=
        (eventually_all_finset F).mpr fun z hz=>by
          by_cases J:c≤z
          · exact (high z hz J).mono fun _ K _=>K
          exact Eventually.of_forall fun _ K=>(J K).elim
      obtain ⟨f,⟨M,_⟩,B,L'⟩:=((vS F).and (FH.and L)).exists
      have e:q=c:=sparse_fixed_loss_roof M B T hfull pb bc sp L'
      exact notF (e ▸ sub (T.mem q (List.getLast_mem ne)))
    exact .inl ⟨P,ap.lt_of_ne fun e=>nsp (e ▸ A.first.sparse),pb,nsp,
      nonsparse_core_origins P nsp⟩
  have Bp:b<reachBound reg p:=lt_of_not_ge fun BP=>by
    obtain ⟨f,L',Q⟩:=(Loss.and (finished_component_positive reg vS P BP bc cq hd T'.len)).exists
    exact Q L'
  have BD:reachBound reg p<D:=reachBound_before_posNext reg small P (pc.trans cD)
  have all:∀ z∈W,z<reachBound reg p:=by
    intro z hz
    exact ((global_reach_iff reg P).mp (fact_head_reach trueRow len hfull
      (by simpa [←eq] using hz))).2
  have neg:∀ᶠ f in U.toFilter,¬Fact (W++[f q]) l:=Loss.mono fun f L=>by
    have Q:=L.2
    have M:W.map (spliceAt c id f)=W:=
      (List.map_congr_left (g:=id) (fun z hz=>if_pos
        (gap z (sub (T'.mem _ (by simp [hz]))) ((all z hz).trans BD)))).trans (List.map_id _)
    rw [List.map_append,M,List.map_singleton,show spliceAt c id f q=f q from if_neg (not_lt.mpr cq)] at Q
    exact Q
  refine .inr ⟨P,Bp,BD,all,?_⟩
  intro d dD
  obtain ⟨f,A,B,C⟩:=((v.external_at_posNext reg small dD Dq).and ((v {q}).and neg)).exists
  exact ⟨f q,A,B.2 _ (by simp),C⟩

#print axioms actual_cap_residual_avoiding
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
