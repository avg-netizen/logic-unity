import LogicUnity.CrossRepo.DotIClosurePositiveRepairStageRoots
import LogicUnity.CrossRepo.ImageCoreCrossingImageRoof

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

theorem PositiveLimit.roof_low (v:PositiveLimit b S U) (x:Ω) :
    ∀ᶠ f in U.toFilter,f x< imageRoof reg U x := by
  have e:S≤ imageRoof reg U x∨∀ᶠ f in U.toFilter,f x< imageRoof reg U x:=
    wellFounded_lt.min_mem {q:Ω | S≤q∨∀ᶠ (f:Ω→Ω) in U.toFilter,f x<q} ⟨S,Or.inl le_rfl⟩
  exact e.elim (fun l=>(v {x}).mono (fun _ K=>(K.2 _ (by simp)).trans_le l)) id

/-- Under upward free drift there are high-preserved boundaries
outside ANY prescribed finite set. This avoids every sparse
adjacent-roof defect at once, rather than advancing one edge
at a time. -/
theorem upward_off_support (v:FreePositiveLimit b S U)
    (N:¬PosRigidOver b b) (up:∀ᶠ f in U.toFilter,b<f b) (F:Finset Ω) :
    ∃ c,b<c∧c<S∧c∉F∧HighPreserved c U := by
  have avoid:∀ᶠ f in U.toFilter,∀ z∈F,f b≠z:=
    (eventually_all_finset F).mpr (fun z _=>v.2 b N z)
  obtain ⟨f,B,R,A⟩:=(up.and ((v.1.roof_low reg b).and avoid)).exists
  let c:=f b
  have bc:b<c:=B
  have cs:c<S:=R.trans_le (imageRoof_le reg U b)
  have notF:c∉F:=fun J=>A _ J rfl
  refine ⟨c,bc,cs,notF,?_⟩
  intro z cz
  refine ((imageRoof_high reg R).and (v.1 {b,z})).mono ?_
  intro g ⟨J,P,_⟩
  exact J.trans (P.1 _ (by simp) _ (by simp) (bc.trans_le cz)).le

/-- At a first failed positive successor step no positive core
may occur from the successor of b up to the stage (because
that core itself would furnish the forbidden positive cover). -/
theorem no_later_core_of_denied (Bad:PositiveDenied reg b F) (bp:b<p) (ps:p<S) :
    ¬PosCoreI p := by
  intro P
  have sb:stepUp reg b≤p:=le_of_not_gt ((cov_step reg b).2 bp)
  obtain ⟨f,J,L⟩:=P F
  exact Bad _ (posCopy_mono_param sb J) (fun _ hz=>(L _ hz).trans ps)

theorem sparse_fixed_loss_roof {ne:xs≠[]} (P:PosCopy b F f)
    (H:∀ z∈F,c≤z→c≤f z) (R:SplitRow F b c xs l)
    (hd:xs.head?=some p) (pb:p<b) (bc:b<c) (sp:Sparse p)
    (L:PositiveLoss c xs l f) :
    xs.getLast ne=c := by
  classical
  have len:=R.len
  let q:=xs.getLast ne
  have last:xs.getLast?=some q:=List.getLast?_eq_some_getLast ne
  have head:xs[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    exact hd
  have SR:=sparse_row L.1 R.len last (head.symm ▸ sp)
  let y:=xs[l]'(by omega)
  have py:Fact [p,y,q] 1:=by
    have T:=pivot_triple L.1 R.len last
    rw [head] at T
    exact T
  have yq:y⋖q:=SR.2
  have yF:y∈F:=R.mem _ (List.getElem_mem _)
  have pF:p∈F:=R.mem _ (List.mem_of_head? hd)
  have qF:q∈F:=R.mem _ (List.getLast_mem ne)
  have cq:c≤q:=by
    obtain ⟨z,hz,cz⟩:=R.upper
    rcases List.mem_iff_getElem.mp hz with ⟨i,hi,eq⟩
    have zq:xs[i]≤q:=by
      dsimp [q]
      rw [List.getLast_eq_getElem ne]
      exact low_of_at (fact_shape L.1).1 (by omega : xs.length-1<xs.length) (by omega : i≤xs.length-1) le_rfl
    exact cz.trans (eq ▸ zq)
  let h:=spliceAt c id f
  have ehead:h p=f p:=(if_pos (pb.trans bc)).trans (P.2.1 _ pF pb).symm
  have eqroof:h q=f q:=if_neg (not_lt.mpr cq)
  have loss (E:h y=f y):False:=by
    have tr:=P.2.2 [p,y,q] 1 (by simp [pF,yF,qF]) py
    have tr':Fact [h p,h y,h q] 1:=by
      rw [ehead,E,eqroof]
      exact tr
    have shape':ShapedFacts.Shape (xs.map h) l:=
      (shape_map_iff_of_strictMonoOn (positive_splice_mono P H) R.mem).mp (fact_shape L.1)
    have size':(xs.map h).length=l+2:=by simpa using SR.1
    have last':(xs.map h).getLast?=some (h q):=by simp [List.getLast?_map,last]
    apply L.2
    apply (one_pin_iff shape' size' last').mpr
    rw [List.getElem_map,List.getElem_map,head]
    exact tr'
  have yc:y<c:=lt_of_not_ge (fun H=>loss (if_neg (not_lt.mpr H)))
  have by':b≤y:=le_of_not_gt (fun yb=>loss ((if_pos yc).trans (P.2.1 _ yF yb).symm))
  have eq:q=c:=cq.antisymm' (le_of_not_gt (fun cq'=>yq.2 yc cq'))
  exact eq


/-- Sparse positive-core heads are completely excluded from a
first positive failure at a NONCORE b. For a downward limit
use the least guarded boundary; for upward drift use one
guarded boundary outside the entire finite support. Remaining
core-headed losses force a cofinal chain of positive-core pin
ancestors after the last cut. The other branch has a noncore
head with its exact reach boundary strictly above b. -/
theorem no_sparse_core_positive_failure (N:¬PosCoreI b) (bs:b<S)
    (A:Cut a) (ab:a≤b) (C:PosCovers b S) (Bad:PositiveDenied reg b F) :
    ∃ U c xs l p,MinimalPositive b S U∧b<c∧c<S∧HighPreserved c U∧
      SplitRow F b c xs l∧xs.head?=some p∧p<c∧Fact xs l∧
      (∀ᶠ f in U.toFilter,PositiveLoss c xs l f)∧
      ((PosCoreI p∧a<p∧p<b∧¬Sparse p∧
        ∀ t<p,∃ r,t<r∧r<p∧Pin r p∧PosCoreI r)∨
       (¬PosCoreI p∧b<reachBound reg p∧
         ∀ z∈xs.dropLast,z<reachBound reg p)) := by
  obtain ⟨U,v⟩:=minimalPositive_iff.mp C
  have nf:¬PosRigidOver b b:=fun R=>by
    obtain ⟨f,J,L⟩:=((positive_step_iff_limit reg).mpr
      ⟨U,v.free.1,v.free.1.rigid R⟩) F
    exact Bad f J L
  rcases U.em (fun f=>f b<b) with down|up
  · obtain ⟨r,c,xs,l,p,R,Rb,bc,cr,cs,high,T,hd,pc,trueRow,L,res⟩:=
      least_component_residual reg v.free.1 N bs Bad A ab
    refine ⟨U,c,xs,l,p,v,bc,cs,high,T,hd,pc,trueRow,L,?_⟩
    rcases res with ⟨pb,P,⟨sp,eq,tr,up⟩|⟨ap,sp,chain⟩⟩|⟨P,rp,B,all⟩
    · obtain ⟨f,D,U⟩:=(down.and up).exists
      exact (D.not_ge U).elim
    · exact .inl ⟨P,ap,pb,sp,chain⟩
    exact .inr ⟨P,B,all⟩
  have up':∀ᶠ f in U.toFilter,b<f b:=(up.and (v.free.2 b nf b)).mono
    fun _ J=>(le_of_not_gt J.1).lt_of_ne (Ne.symm J.2)
  obtain ⟨c,bc,cs,notF,high⟩:=upward_off_support reg v.free nf up' F
  obtain ⟨xs,l,T,L⟩:=uniform_positive_error reg v.free.1 Bad bc cs high
  have trueRow:Fact xs l:=(L.exists.choose_spec).1
  have len:=T.len
  have ne:xs≠[]:=by intro e;simp [e] at len
  let p:=xs.head ne
  have hd:xs.head?=some p:=List.head?_eq_some_head ne
  have pc:p<c:=by
    obtain ⟨z,hz,_,zc⟩:=T.low
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    have pair:=T.strict
    rw [e] at pair hz
    rcases List.mem_cons.mp hz with e|e
    · exact e ▸ zc
    exact ((List.pairwise_cons.mp pair).1 _ e).trans zc
  have ap:a≤p:=by
    by_contra! pa
    obtain ⟨z,hz,bz,zc⟩:=T.low
    obtain ⟨w,hw,cw⟩:=T.upper
    have zz:z∈xs.dropLast:=by
      rw [←List.dropLast_append_getLast ne] at hz
      rcases List.mem_append.mp hz with in'|last
      · exact in'
      have eq:z=xs.getLast ne:=List.mem_singleton.mp last
      have wle:w≤xs.getLast ne:=by
        obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hw
        rw [List.getLast_eq_getElem ne]
        exact low_of_at T.strict (by omega : xs.length-1<xs.length) (by omega : i≤xs.length-1) le_rfl
      exact ((zc.trans_le cw).not_ge (wle.trans_eq eq.symm)).elim
    exact (A trueRow len ⟨p,List.mem_of_head? hd,pa⟩ z zz).not_ge (ab.trans bz)
  refine ⟨U,c,xs,l,p,v,bc,cs,high,T,hd,pc,trueRow,L,?_⟩
  by_cases P:PosCoreI p
  · have pb:p<b:=lt_of_not_ge fun bp=>by
      rcases bp.eq_or_lt with e|e
      · exact N (e.symm ▸ P)
      exact no_later_core_of_denied reg Bad e (pc.trans cs) P
    have nonsparse:¬Sparse p:=by
      intro sp
      have FH:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=by
        refine (eventually_all_finset F).mpr ?_
        intro z hz
        by_cases Z:c≤z
        · exact (high z Z).mono (fun _ J _=>J)
        exact Eventually.of_forall (fun _ J=>(Z J).elim)
      obtain ⟨f,⟨M,_⟩,B,L'⟩:=((v.free.1 F).and (FH.and L)).exists
      -- sparse_fixed_loss identifies the actual row roof; it is
      -- a support coordinate. Re-use the one-pin proof via equality.
      have h0:xs[0]'(by omega)=p:=by
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
        exact hd
      let q:=xs.getLast ne
      have last:xs.getLast?=some q:=List.getLast?_eq_some_getLast ne
      have SR:=sparse_row trueRow len last (h0.symm ▸ sp)
      let y:=xs[l]'(by omega)
      -- Any sparse defect has the roof c. Rather than relying on
      -- an existential pivot equality, derive it by the same
      -- one-pin reduction (provided below by a strengthened lemma).
      have eq:q=c:=sparse_fixed_loss_roof M B T hd pb bc sp L'
      exact notF (eq ▸ T.mem q (List.getLast_mem ne))
    exact .inl ⟨P,ap.lt_of_ne fun e=>nonsparse (e ▸ A.first.sparse),pb,nonsparse,
      nonsparse_core_origins P nonsparse⟩
  let q:=xs.getLast ne
  let W:=xs.dropLast
  have eq:W++[q]=xs:=List.dropLast_append_getLast ne
  have Wne:W≠[]:=by
    intro E
    have len':xs.dropLast.length=0:=by simp [W] at E; simp [E]
    rw [List.length_dropLast] at len'
    omega
  have hd':W.head?=some p:=by
    have eq':xs.head?=W.head?:=by
      rw [←eq]
      cases hW:W with
      | nil=>exact (Wne hW).elim
      | cons w tl=>simp
    exact eq'.symm.trans hd
  have cq:c≤q:=by
    obtain ⟨z,hz,cz⟩:=T.upper
    rw [←eq] at hz
    rcases List.mem_append.mp hz with e|e
    · exact cz.trans ((List.pairwise_append.mp (eq.symm ▸ T.strict)).2.2 z e q (by simp)).le
    · exact cz.trans_eq (List.mem_singleton.mp e)
  have B:b<reachBound reg p:=lt_of_not_ge fun BP=>by
    have Q:=finished_component_positive reg v.free.1 P BP bc cq hd' (eq.symm ▸ len)
    rw [eq] at Q
    obtain ⟨f,L',Q'⟩:=(L.and Q).exists
    exact Q' L'
  exact .inr ⟨P,B,fun z hz=>((global_reach_iff reg P).mp (fact_head_reach trueRow len hd hz)).2⟩

#print axioms upward_off_support
#print axioms no_later_core_of_denied
#print axioms no_sparse_core_positive_failure
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
