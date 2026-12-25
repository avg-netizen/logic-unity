import LogicUnity.CrossRepo.DotIClosurePositiveRepairBase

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
variable {a b c d p q r z:Ω} {F G:Finset Ω} {U:Ultrafilter (Ω→Ω)}
variable {W xs:List Ω} {l:ℕ}

/-- Completed noncore components cannot support a source
positive loss, even using positive-only copies. -/
theorem finished_component_positive (v:PositiveLimit b S U) (N:¬PosCoreI p)
    (Bp:reachBound reg p≤b) (bc:b<c) (cq:c≤q)
    (hd:W.head?=some p) (len:l+2≤(W++[q]).length) :
    ∀ᶠ f in U.toFilter,¬PositiveLoss c (W++[q]) l f := by
  refine (v (W++[q]).toFinset).mono ?_
  intro f J ⟨T,L⟩
  have source:∀ z∈W,z<b:=by
    intro z hz
    have R:=fact_head_reach (b:=p) T len (by
      obtain ⟨w,e⟩:=List.head?_eq_some_iff.mp hd
      rw [e];simp) (z:=z) (by simpa using hz)
    exact ((global_reach_iff reg N).mp R).2.trans_le Bp
  let h:=spliceAt c id f
  have eq:(W++[q]).map h=(W++[q]).map f:=by
    rw [List.map_append,List.map_append,List.map_singleton,List.map_singleton,
      show h q=f q from if_neg (not_lt.mpr cq)]
    congr 1
    exact List.map_congr_left (fun z hz=>
      (if_pos ((source z hz).trans bc)).trans
      (J.1.2.1 _ (by simp [hz]) (source z hz)).symm)
  exact L (eq.symm ▸ J.1.2.2 _ _ (fun z hz=>List.mem_toFinset.mpr hz) T)

/-- At the end of the relative component the actual positive
defect is either positive-core-headed (necessarily fixed head
strictly below that component), or a terminal defect with every
proper point inside the component. There is no negative-gain
branch. -/
theorem actual_positive_component (v:PositiveLimit b S U) (N:¬PosCoreI b)
    (bs:b<S) (J:PositiveDenied reg b F) :
    ∃ r c p W q l,RelativeRoot r∧Reach r b∧c=reachBound reg r∧b<c∧c<S∧
      SplitRow F b c (W++[q]) l∧W.head?=some p∧p<c∧c≤q∧
      Fact (W++[q]) l∧
      (∀ᶠ f in U.toFilter,PositiveLoss c (W++[q]) l f)∧
      ((PosCoreI p∧p<r)∨ (¬PosCoreI p∧r≤p∧
        b<reachBound reg p∧(∀ z∈W,z<reachBound reg p)∧
        ∀ᶠ f in U.toFilter,¬Fact (W++[f q]) l)) := by
  obtain ⟨r,R,Rb,bc,cs⟩:=component_internal_positive reg
    (positiveLimit_iff.mpr ⟨U,v⟩) N bs
  let c:=reachBound reg r
  obtain ⟨xs,l,T,chg⟩:=uniform_positive_error reg v J bc cs
    (fun z cz=>v.high_side reg R.1 Rb.1 cz)
  have ne:xs≠[]:=by intro e;have n:=T.len;simp [e] at n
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
  have C:∀ᶠ f in U.toFilter,PositiveLoss c (W++[q]) l f:=by rwa [eq]
  have trueRow:Fact (W++[q]) l:=(C.exists.choose_spec).1
  have hfull:(W++[q]).head?=some p:=by
    obtain ⟨L,LH⟩:=List.head?_eq_some_iff.mp hd
    rw [LH];simp
  obtain ⟨z,zmem,_,zc⟩:=T'.low
  have pc:p<c:=by
    obtain ⟨L,LH⟩:=List.head?_eq_some_iff.mp hfull
    have pair:=T'.strict
    rw [LH] at pair zmem
    rcases List.mem_cons.mp zmem with e|e
    · exact e ▸ zc
    · exact ((List.pairwise_cons.mp pair).1 _ e).trans zc
  obtain ⟨z,zmem,cz⟩:=T'.upper
  have cq:c≤q:=by
    rcases List.mem_append.mp zmem with e|e
    · exact cz.trans ((List.pairwise_append.mp T'.strict).2.2 z e q (by simp)).le
    · exact cz.trans_eq (List.mem_singleton.mp e)
  refine ⟨r,c,p,W,q,l,R,Rb,rfl,bc,cs,T',hd,pc,cq,trueRow,C,?_⟩
  by_cases P:PosCoreI p
  · exact .inl ⟨P,lt_of_not_ge (fun rp=>(relative_wall reg R.1 rp pc).1 P)⟩
  have bounds:=component_bounds reg R P pc
  have B:b<reachBound reg p:=lt_of_not_ge (fun Pb=>by
    obtain ⟨f,L,E⟩:=(C.and (finished_component_positive reg v P Pb bc cq hd T'.len)).exists
    exact E L)
  have rp:r≤p:=le_of_not_gt (fun pr=>B.not_ge ((bounds.2 pr).trans Rb.1))
  have all:∀ z∈W,z<reachBound reg p:=by
    intro z hz
    exact ((global_reach_iff reg P).mp
      (fact_head_reach trueRow T'.len hfull (by simpa using hz))).2
  refine .inr ⟨P,rp,B,all,C.mono ?_⟩
  intro f L
  have LL:=L.2
  unfold spliceAt at LL
  rw [List.map_append,List.map_singleton,
    show W.map (fun z=>if z<c then id z else f z)=W from
      (List.map_congr_left (g:=id) (fun z hz=>if_pos ((all z hz).trans_le bounds.1))).trans (List.map_id _),
    if_neg (not_lt.mpr cq)] at LL
  exact LL

/-- A cofinal positive stage has genuine high-side guards
for every external point. These use finite positive type
obstructions, not signed local reflection. -/
theorem PositiveLimit.external (v:PositiveLimit b S U)
    (small:(Set.Iio b).Countable) (top:posNext b=S) (ds:d<S) (sq:S≤q) :
    ∀ᶠ f in U.toFilter,d<f q := by
  have no:¬PosCovers b d:=fun C=> ((posNext_spec reg small).2.2.1 _ C).not_gt (top.symm ▸ ds)
  classical
  unfold PosCovers at no
  push Not at no
  obtain ⟨G,N⟩:=no
  -- We need a witness with all source points below q. Positive
  -- coverage at S supplies such a witness by composition.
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
    exact (L _ hw).trans_le sq
  refine (v (insert q A)).mono ?_
  intro f ⟨J,_⟩
  obtain ⟨z,hz,B⟩:=bad f (posCopy_mono_subset J (Finset.subset_insert _ _))
  exact B.trans_lt (J.1 _ (Finset.mem_insert_of_mem hz) _ (by simp) (Aq _ hz))

#print axioms finished_component_positive
#print axioms actual_positive_component
#print axioms PositiveLimit.external
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
