import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteTailDescend
import LogicUnity.CrossRepo.DotIClosurePositiveRepairLastCutCollapse
import LogicUnity.CrossRepo.ImageCoreCrestBlockExact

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
/-- Direct application of the tail descent theorem to the
noncore terminal gain in the actual positive cap residual:
it can exist ONLY if a nonsparse older positive core has
a genuine proper crossing of the original component root.
This is not merely another core somewhere below the cap. -/
theorem actual_cap_gain_requires_unbounded_crossing
    (small:(Set.Iio b).Countable) (Dnc:¬PosCoreI (posNext b))
    (N:¬PosCoreI p) (bp:b<reachBound reg p)
    (pD:p<posNext b) (hd:W.head?=some p)
    (lo:∀ z∈W,z<reachBound reg p)
    (len:l+2≤(W++[q]).length) (dq:posNext b≤q)
    (T:Fact (W++[q]) l)
    (gain:∀ t<posNext b,∃ y,t<y∧y<posNext b∧¬Fact (W++[y]) l) :
    ∃ a,RelativeRoot a∧a<p∧p<reachBound reg a∧reachBound reg a<posNext b∧
      ∃ p' V m z,p'<a∧p'<b∧PosCoreI p'∧¬Sparse p'∧
        V.head?=some p'∧Fact V m∧m+2≤V.length∧z∈V.dropLast∧a<z∧∀ n,∃ y,Width reg (n+1) p' y := by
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
  have Nold:¬OldFinite reg base:=by
    intro old
    obtain ⟨c,Bc,cD,root,_⟩:=noncore_stage_core_crossings reg small Dnc bB.le BD
    obtain ⟨y,cy,yD,L⟩:=gain c cD
    exact L (relative_root_tail_descends_finite reg (cov_step reg a) old root
      (fun t bt tc=>noCore _ bt (tc.trans cD)) cy.le (yD.le.trans dq)
      (fun t ht=>⟨(below _ ht).1,(below _ ht).2.trans Bc⟩) T)
  unfold OldFinite at Nold
  push Not at Nold
  obtain ⟨V,m,p',T',len',hd',pbase,⟨z,zm,bz⟩,nsp,uncap⟩:=Nold
  have pa:p'≤a:=le_of_not_gt ((cov_step reg a).2 · pbase)
  have pa':p'<a:=pa.lt_of_ne (fun e=>nsp (e.symm ▸ relative_root_sparse R))
  have az:a<z:=(cov_step reg a).1.trans_le bz
  have P:PosCoreI p':=by
    by_contra! H
    exact R.2 _ pa' H ((fact_head_reach T' len' hd' zm).trim pa'.le az.le)
  have pb:p'<b:=lt_of_not_ge fun H=>(noncore_positive_band reg small Dnc H
    (pa'.trans (ap.trans_lt pD))).1 P
  have active:Active a:=⟨p,ap',(global_reach_iff reg R.1).mpr ⟨ap,pB⟩⟩
  have noprev:∀ t,¬t⋖a:=fun t E=>ImageCoreCrestBlockExact.succ_not_active E active
  have crest:crest reg p'≤base:=(crest_le (run_below reg pa' noprev)).trans (cov_step reg a).1.le
  have wide:∀ n,∃ y,Width reg (n+1) p' y:=by
    intro n
    by_contra! H
    exact (uncap n H).not_ge crest
  exact ⟨a,R,ap',pB,BD,p',V,m,z,pa',pb,P,nsp,hd',T',len',zm,az,wide⟩


#print axioms actual_cap_gain_requires_unbounded_crossing
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
