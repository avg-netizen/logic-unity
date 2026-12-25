import LogicUnity.CrossRepo.DotIClosurePositiveRepairNoSparse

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

theorem PositiveLimit.at_larger_cap (v:PositiveLimit b c U) (cd:c≤d):
    PositiveLimit b d U:=fun F=>(v F).mono fun _ H=>⟨H.1,fun z hz=>(H.2 _ hz).trans_le cd⟩

include reg
/-- Exterior source coordinates are cofinally high at the actual
positive stage, even when that stage is strictly below S. -/
theorem PositiveLimit.external_at_posNext (v:PositiveLimit b (posNext b) U)
    (small:(Set.Iio b).Countable) (dc:d<posNext b) (cq:posNext b≤q) :
    ∀ᶠ f in U.toFilter,d<f q := by
  have no:¬PosCovers b d:=fun C=>((posNext_spec reg small).2.2.1 _ C).not_gt dc
  classical
  unfold PosCovers at no
  push Not at no
  obtain ⟨G,N⟩:=no
  obtain ⟨g,P,L⟩:=(positiveLimit_iff.mpr ⟨U,v⟩) G
  let A:=G.image g
  have bad : ∀ h,PosCopy b A h→∃ z∈A,d≤h z:=by
    intro h H
    have sub (z) (hz:z∈G):g z∈A:=Finset.mem_image_of_mem _ hz
    obtain ⟨z,hz,B⟩:=N (h∘g) (posCopy_comp le_rfl P sub H)
    exact ⟨g z,sub z hz,B⟩
  have Aq:∀ z∈A,z<q:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
    exact (L _ hw).trans_le cq
  refine (v (insert q A)).mono ?_
  intro f ⟨J,_⟩
  obtain ⟨z,hz,B⟩:=bad f (posCopy_mono_subset J (Finset.subset_insert _ _))
  exact B.trans_lt (J.1 _ (Finset.mem_insert_of_mem hz) _ (by simp) (Aq _ hz))

theorem uniform_positive_error_support (v:PositiveLimit b S U) (N:PositiveDenied reg b F)
    (bc:b<c) (cs:c<S)
    (H:∀ z∈F,c≤z→∀ᶠ f in U.toFilter,c≤f z) :
    ∃ xs l,SplitRow F b c xs l ∧ ∀ᶠ f in U.toFilter,PositiveLoss c xs l f := by
  classical
  by_contra! e
  let A:=(F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have t:∀ᶠ f in U.toFilter,∀ i∈A,SplitRow F b c i.1 i.2→¬PositiveLoss c i.1 i.2 f:=by
    refine (eventually_all_finset A).mpr ?_
    intro i hi
    by_cases J:SplitRow F b c i.1 i.2
    · exact (e _ _ J).mono fun _ K _=>K
    exact Eventually.of_forall (fun _ Q=>(J Q).elim)
  have high:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=by
    refine (eventually_all_finset F).mpr ?_
    intro z hz
    by_cases cz:c≤z
    · exact (H z hz cz).mono (fun _ Q _=>Q)
    exact Eventually.of_forall (fun _ Q=>(cz Q).elim)
  obtain ⟨f,⟨J,B⟩,K,L⟩:=((v F).and (high.and t)).exists
  obtain ⟨xs,l,D,M⟩:=N.error reg bc cs J B K
  exact L _ D.finite D M

theorem stage_has_room (small:(Set.Iio b).Countable) (N:¬PosCoreI b) :
    ∀ F:Finset Ω,∃ c,b<c∧c<posNext b∧(∀ z∈F,z<posNext b→z<c) := by
  classical
  have bc:b<posNext b:=(posNext_spec reg small).1.lt_of_ne
    (fun E=>N ((posNext_eq_iff reg small).mp E.symm))
  intro F
  let G:=insert b (F.filter (· <posNext b))
  have ne:G.Nonempty:=Finset.insert_nonempty _ _
  have all:∀ z∈G,z<posNext b:=fun z hz=>(Finset.mem_insert.mp hz).elim
    (fun E=>E.symm ▸ bc) (fun J=>(Finset.mem_filter.mp J).2)
  have L:G.max' ne<posNext b:=all _ (G.max'_mem ne)
  obtain ⟨c,mc,cC⟩:∃ c,G.max' ne<c∧c<posNext b:=by
    by_contra! K
    exact posNext_not_covBy reg small ⟨L,fun z mz zC=>(K z mz).not_gt zC⟩
  refine ⟨c,(G.le_max' _ (by simp [G])).trans_lt mc,cC,?_⟩
  intro z hz zC
  exact (G.le_max' _ (by simp [G,hz,zC])).trans_lt mc

/-- The actual positive parameter cap, not the signed cap, is
enough to eliminate all sparse-core defects AND all noncore
proper crossing. A first positive failure at noncore b forces
one of:
(1) a non-sparse OLD positive-core head strictly above the
last lower cut; or
(2) a fixed genuinely true noncore terminal row with cofinally
FALSE roofs below the first POSITIVE stage. This is a
cofinal GAIN obstruction, distinct from the earlier cofinal
loss (true below, false at the stage). -/
theorem actual_cap_residual (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (ab:a≤b) (C:PosCovers b S) (Bad:PositiveDenied reg b F) :
    let D:=posNext b
    ¬PosCoreI D∧RelativeRoot D∧∃ U c W l p q,
      PositiveLimit b D U∧b<c∧c<D∧c∉F∧
      (∀ z∈F,z<D→z<c)∧SplitRow F b c (W++[q]) l∧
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
  obtain ⟨c,bc,cD,gap⟩:=stage_has_room reg small N F
  have notF:c∉F:=fun J=>(lt_irrefl _ (gap c J cD))
  have high:∀ z∈F,c≤z→∀ᶠ f in U.toFilter,c≤f z:=by
    intro z hz cz
    have Dz:D≤z:=le_of_not_gt fun L=>(gap z hz L).not_ge cz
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
  have Dq:D≤q:=le_of_not_gt (fun L=>(gap q (T.mem _ (List.getLast_mem ne)) L).not_ge cq)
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
      exact notF (e ▸ T.mem q (List.getLast_mem ne))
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
        (gap z (T'.mem _ (by simp [hz])) ((all z hz).trans BD)))).trans (List.map_id _)
    rw [List.map_append,M,List.map_singleton,show spliceAt c id f q=f q from if_neg (not_lt.mpr cq)] at Q
    exact Q
  refine .inr ⟨P,Bp,BD,all,?_⟩
  intro d dD
  obtain ⟨f,A,B,C⟩:=((v.external_at_posNext reg small dD Dq).and ((v {q}).and neg)).exists
  exact ⟨f q,A,B.2 _ (by simp),C⟩

#print axioms PositiveLimit.external_at_posNext
#print axioms uniform_positive_error_support
#print axioms stage_has_room
#print axioms actual_cap_residual
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
