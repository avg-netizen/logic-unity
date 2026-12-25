import LogicUnity.CrossRepo.DotIClosurePositiveRepairThinDescend
import LogicUnity.CrossRepo.DotIClosurePositiveRepairLastCutCollapse
import LogicUnity.CrossRepo.ImageCoreCofinalLiftBands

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


/-- Thick in this statement means the ACTUAL row is not a
single-pivot adjacent-roof row, not simply that its head
has other nonsparse behaviour. Such a row witnesses Width 1. -/
theorem thick_width_one (T:Fact W l) (len:l+2≤W.length)
    (hd:W.head?=some p) (N:¬ThinAt W l) : ∃ y,Width reg 1 p y := by
  classical
  have ne:W≠[]:=by intro e;simp [e] at len
  let q:=W.getLast ne
  let y:=W[l]'(by omega)
  have last:W.getLast?=some q:=List.getLast?_eq_some_getLast ne
  have head:W[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    exact hd
  have Tr:Fact [p,y,q] 1:=by
    have K:=pivot_triple T len last
    rw [head] at K
    exact K
  have Y:=triple_shape Tr
  refine ⟨y,q,?_,Tr⟩
  have runeq:run reg y 1=stepUp reg y:=by simp [run]
  rw [runeq]
  by_contra! short
  have eq:q=stepUp reg y:=short.antisymm (le_of_not_gt ((cov_step reg y).2 Y.2))
  have cov:y⋖q:=eq.symm ▸ cov_step reg y
  have size:W.length=l+2:=by
    by_contra! ne'
    have L:l+1<W.length:=by omega
    let t:=W[l+1]'L
    have pw:=List.pairwise_iff_getElem.mp (fact_shape T).1
    have yt:y<t:=pw l (l+1) _ _ (by omega)
    have tq:t<q:=by
      dsimp [q,t]
      rw [List.getLast_eq_getElem ne]
      exact pw (l+1) (W.length-1) _ _ (by omega)
    exact cov.2 yt tq
  exact N ⟨y,q,List.getElem?_eq_getElem (by omega),last,size,cov⟩

theorem cap_zero_thin (C:Cap reg 0 p) (T:Fact W l) (len:l+2≤W.length)
    (hd:W.head?=some p) : ThinAt W l := by
  by_contra! N
  obtain ⟨y,H⟩:=thick_width_one reg T len hd N
  exact C _ H

theorem thin_fixed_loss (P:PosCopy b F f)
    (H:∀ z∈F,c≤z→c≤f z) (R:SplitRow F b c xs l)
    (hd:xs.head?=some p) (pb:p<b) (bc:b<c) (thin:ThinAt xs l)
    (L:PositiveLoss c xs l f) :
    ∃ y,b≤y∧y⋖c∧Fact [p,y,c] 1∧xs.getLast?=some c := by
  classical
  have len:=R.len
  have ne:xs≠[]:=by intro e;simp [e] at len
  let q:=xs.getLast ne
  have last:xs.getLast?=some q:=List.getLast?_eq_some_getLast ne
  have head:xs[0]'(by omega)=p:=by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    exact hd
  let y:=xs[l]'(by omega)
  obtain ⟨u,w,U,Z,sz,B'⟩:=thin
  have uy:u=y:=Option.some.inj (U.symm.trans (List.getElem?_eq_getElem (by omega)))
  have wq:w=q:=Option.some.inj (Z.symm.trans last)
  have SR:xs.length=l+2∧y⋖q:=⟨sz,wq ▸ uy ▸ B'⟩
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
  exact ⟨y,by',eq ▸ yq,eq ▸ py,eq ▸ last⟩

include reg in
/-- Direct application of the tail descent theorem to the
noncore terminal gain in the actual positive cap residual:
it can exist ONLY if a nonsparse older positive core has
a genuine proper crossing of the original component root.
This is not merely another core somewhere below the cap. -/
theorem actual_cap_gain_requires_thick_crossing
    (small:(Set.Iio b).Countable) (Dnc:¬PosCoreI (posNext b))
    (N:¬PosCoreI p) (bp:b<reachBound reg p)
    (pD:p<posNext b) (hd:W.head?=some p)
    (lo:∀ z∈W,z<reachBound reg p)
    (len:l+2≤(W++[q]).length) (dq:posNext b≤q)
    (T:Fact (W++[q]) l)
    (gain:∀ t<posNext b,∃ y,t<y∧y<posNext b∧¬Fact (W++[y]) l) :
    ∃ a,RelativeRoot a∧a<p∧p<reachBound reg a∧reachBound reg a<posNext b∧
      ∃ p' V m z,p'<a∧p'<b∧PosCoreI p'∧¬Sparse p'∧
        V.head?=some p'∧Fact V m∧m+2≤V.length∧z∈V.dropLast∧a<z∧¬ThinAt V m := by
  classical
  obtain ⟨a,R,ap,pB⟩:=(component_exact reg N).exists
  have BD:reachBound reg a<posNext b:=reachBound_before_posNext reg small R.1 (ap.trans_lt pD)
  have Bp:reachBound reg p≤reachBound reg a:=global_laminar reg R.1 ap pB
  have Bq:reachBound reg p<q:=Bp.trans_lt (BD.trans_le dq)
  have ap':a<p:=ap.lt_of_ne (fun e=>(root_external_impossible reg (e ▸ R) hd len Bq) T)
  let base:=stepUp reg a
  have basep:base≤p:=le_of_not_gt (fun H=>(cov_step reg a).2 ap' H)
  have bB:b<reachBound reg a:=bp.trans_le Bp
  have below:∀ t∈W,base≤t∧t<reachBound reg a:=by
    intro t ht
    have pw:=(fact_shape T).1
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
    have m:t∈W:=ht
    rw [e] at m
    have pt:p≤t:=by
      rcases List.mem_cons.mp m with e'|e'
      · exact e'.ge
      rw [e] at pw
      exact ((List.pairwise_cons.mp pw).1 _ (List.mem_append_left _ e')).le
    exact ⟨basep.trans pt,(lo _ ht).trans_le Bp⟩
  -- No positive core can lie in the native tail from base
  -- through the actual cap: inside the component this follows
  -- from Reach, and beyond its wall from the positive stage law.
  have noCore:∀ t,base≤t→t<posNext b→¬PosCoreI t:=by
    intro t bt td
    by_cases tB:t<reachBound reg a
    · exact (relative_wall reg R.1 ((cov_step reg a).1.le.trans bt) tB).1
    exact (noncore_positive_band reg small Dnc (bB.le.trans (le_of_not_gt tB)) td).1
  have Nold:¬OldThin base:=by
    intro old
    obtain ⟨c,Bc,cD,root,_⟩:=noncore_stage_core_crossings reg small Dnc bB.le BD
    obtain ⟨y,cy,yD,L⟩:=gain c cD
    exact L (relative_root_tail_descends_thin reg (cov_step reg a) old root
      (fun t bt tc=>noCore _ bt (tc.trans cD)) cy.le (yD.le.trans dq)
      (fun t ht=>⟨(below _ ht).1,(below _ ht).2.trans Bc⟩) T)
  unfold OldThin at Nold
  push Not at Nold
  obtain ⟨V,m,p',T',len',hd',pbase,⟨z,zm,bz⟩,thick⟩:=Nold
  have nsp:¬Sparse p':=fun H=>thick (thin_of_sparse T' len' hd' H)
  have pa:p'≤a:=le_of_not_gt ((cov_step reg a).2 · pbase)
  have pa':p'<a:=pa.lt_of_ne (fun e=>nsp (e.symm ▸ relative_root_sparse R))
  have az:a<z:=(cov_step reg a).1.trans_le bz
  have P:PosCoreI p':=by
    by_contra! H
    exact R.2 _ pa' H ((fact_head_reach T' len' hd' zm).trim pa'.le az.le)
  have pb:p'<b:=lt_of_not_ge fun H=>(noncore_positive_band reg small Dnc H
    (pa'.trans (ap.trans_lt pD))).1 P
  exact ⟨a,R,ap',pB,BD,p',V,m,z,pa',pb,P,nsp,hd',T',len',zm,az,thick⟩


include reg in
/-- Both actual first-positive-cap branches require an OLD
CORE WITH A WIDTH-ONE NATIVE ROW, not merely a nonsparse
head. In the old-core-loss branch the actual failing row
is thick (a thin row could fail only at the split roof,
which was chosen outside the finite support). In the
noncore-gain branch the old-core crossing is itself thick,
by OldThin relative descent. -/
theorem first_positive_failure_requires_width_one
    (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (Ac:PosCoreI a) (ab:a≤b)
    (C:PosCovers b S) (Bad:PositiveDenied reg b F) :
    ∃ p,a<p∧p<b∧PosCoreI p∧∃ y,Width reg 1 p y := by
  classical
  obtain ⟨Dnc,root,U,c,W,l,p,q,v,bc,cD,notF,gap,split,hd,pc,Dq,T,loss,alt⟩:=
    actual_cap_residual reg small N A ab C Bad
  rcases alt with ⟨P,ap,pb,nsp,_⟩|⟨Np,bB,BD,lo,gain⟩
  · have ds:(posNext b)≤S:=(posNext_spec reg small).2.2.1 _ C
    have FH:∀ᶠ f in U.toFilter,∀ z∈F,c≤z→c≤f z:=by
      refine (eventually_all_finset F).mpr fun z hz=>?_
      by_cases H:c≤z
      · have Dz:posNext b≤z:=le_of_not_gt (fun L=>(gap z hz L).not_ge H)
        exact (v.external_at_posNext reg small cD Dz).mono fun _ J _=>J.le
      exact Eventually.of_forall (fun _ J=>(H J).elim)
    obtain ⟨f,⟨K,_⟩,H,L⟩:=((v F).and (FH.and loss)).exists
    have hfull:(W++[q]).head?=some p:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
      rw [e];simp
    have thick:¬ThinAt (W++[q]) l:=by
      intro J
      obtain ⟨y,by',cov,tr,last⟩:=thin_fixed_loss K H split hfull pb bc J L
      have eq:q=c:=Option.some.inj ((by simp : (W++[q]).getLast?=some q).symm.trans last)
      exact notF (eq ▸ split.mem q (by simp))
    obtain ⟨y,Y⟩:=thick_width_one reg T split.len hfull thick
    exact ⟨p,ap,pb,P,y,Y⟩
  obtain ⟨r,R,rp,pB,rD,p',V,m,z,pr,pb,P,nsp,hd',TV,len,zm,rz,thick⟩:=
    actual_cap_gain_requires_thick_crossing reg small Dnc Np bB (pc.trans cD)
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
  obtain ⟨y,Y⟩:=thick_width_one reg TV len hd' thick
  exact ⟨p',ap',pb,P,y,Y⟩


include reg in
theorem positive_step_of_cap_zero_old_cores
    (small:(Set.Iio b).Countable) (N:¬PosCoreI b)
    (A:Cut a) (Ac:PosCoreI a) (ab:a≤b)
    (C:PosCovers b S) (cap:∀ p,a<p→p<b→PosCoreI p→Cap reg 0 p) :
    PosCovers (stepUp reg b) S := by
  classical
  by_contra! fail
  unfold PosCovers at fail
  push Not at fail
  obtain ⟨F,H⟩:=fail
  have Bad:PositiveDenied reg b F:=fun f J L=>by
    obtain ⟨x,hx,Z⟩:=H f J
    exact (L _ hx).not_ge Z
  obtain ⟨p,ap,pb,P,y,Y⟩:=first_positive_failure_requires_width_one reg small N A Ac ab C Bad
  exact cap _ ap pb P _ Y

#print axioms thick_width_one
#print axioms thin_fixed_loss
#print axioms actual_cap_gain_requires_thick_crossing
#print axioms first_positive_failure_requires_width_one
#print axioms positive_step_of_cap_zero_old_cores
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
