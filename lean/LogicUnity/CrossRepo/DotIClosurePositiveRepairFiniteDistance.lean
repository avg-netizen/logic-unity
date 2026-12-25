import LogicUnity.CrossRepo.DotIClosurePositiveRepairMinRequest
import LogicUnity.CrossRepo.ImageCoreCofinalLiftOmega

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
variable {p q r a b x y z d:Ω} {P Q:List (Ω×Ω)}
variable {l n:ℕ} {W:List Ω}

include reg in
/-- No matter how high the roof, a completed request at the
n-th successor of an old left pin has its paired reply at
most the n-th successor of the old right pin. The full
reflection tests see every one of the n right successors;
their images must occupy strictly increasing places. -/
theorem finite_distance_reply_bound {v:Ω×Ω} (V:v∈P) (n:ℕ)
    (T:Fact (pairedProper (P++[(run reg v.1 n,y)]) []++[q]) (P.length+1)) :
    y≤run reg v.2 n := by
  by_contra! R
  classical
  let Q:=P++[(run reg v.1 n,y)]
  have ne:Q≠[]:=by simp [Q]
  let h:=Q.head ne
  have hd:=paired_head (M:=[]) (List.head?_eq_some_head ne)
  have T':Fact (pairedProper Q []++[q]) Q.length:=by simpa [Q] using T
  have pw:(pairedProper Q []).Pairwise (· < ·):=(List.pairwise_append.mp (fact_shape T').1).1
  have ref:Refl (BelowR Fact q) (pairedProper Q []) q (Q.length+([ ]:List Ω).length):=by
    simpa using (fact_unfold (c:=q) (by simp) T').1.2.1
  have PR:PRefl h.1 q Q:=(prefl_iff hd pw).mpr ref
  have Y:(run reg v.1 n,y)∈Q:=by simp [Q]
  have V':v∈Q:=List.mem_append_left _ V
  have yq:y<q:=before_last T' _ (by simp [pairedProper,List.mem_map_of_mem Y])
  let F:=insert y ((Finset.range (n+1)).image (run reg v.2))
  have inc (k:ℕ) (kn:k≤n):run reg v.2 k∈F:=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have yF:y∈F:=by simp [F]
  have low:∀ z∈F,z<q:=by
    intro z hz
    rcases Finset.mem_insert.mp hz with e|e
    · exact e.symm ▸ yq
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp e
    exact ((run_strict reg v.2).monotone (by have := Finset.mem_range.mp hk;omega : k≤n)).trans_lt (R.trans yq)
  obtain ⟨f,M,fix,pin,keep⟩:=PR F low
  have f0:f (run reg v.2 0)=v.1:=by
    change f v.2=v.1
    exact pin _ V' (inc 0 (by omega))
  have fy:f y=run reg v.1 n:=pin _ Y yF
  have bound:∀ k≤n,run reg v.1 k≤f (run reg v.2 k):=by
    intro k
    induction k with
    | zero=>intro _;exact f0.ge
    | succ k ih=>
      intro kn
      have kn':k≤n:=by omega
      have h:=M _ (inc k kn') _ (inc (k+1) kn) (run_cov reg v.2 k).1
      have J:run reg v.1 k<f (run reg v.2 (k+1)):=(ih kn').trans_lt h
      exact le_of_not_gt (fun E=>(run_cov reg v.1 k).2 J E)
  exact (bound n le_rfl).not_gt (fy ▸ M _ (inc n le_rfl) _ yF R)

include reg in
/-- Every true completed finite-distance answer belongs to the
same FINITE successor band, independent of its terminal roof. -/
theorem completed_finite_band {v:Ω×Ω} (V:v∈P) (n:ℕ) (vy:v.2<y)
    (T:Fact (pairedProper (P++[(run reg v.1 n,y)]) []++[q]) (P.length+1)) :
    y∈(Finset.range n).image (fun i=>run reg v.2 (i+1)) := by
  obtain ⟨i,hi,eq⟩:=run_index vy (finite_distance_reply_bound reg V n T)
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,eq⟩

include reg in
/-- Any finite-distance request on a recurrent suitable row has
an ACTUAL recurrent reply. This is not a finite-case search:
reflection bounds the reply pool by the request's finite
distance, and a finite union of countertests extracts one
stable reply at the limit. Works also at stride two, with
its original pointer clause retained. -/
theorem recurrent_finite_request (wide:2≤P.length)
    (v:Ω×Ω) (V:v∈P) (n:ℕ)
    (Rec:Recurs d (pairedProper P []) P.length)
    (Req:ReqAt (pairedProper P []++[d]) P.length [run reg v.1 n]) :
    ∃ y,Answer (BelowR Fact d) (pairedProper P []++[d]) P.length
      [run reg v.1 n] [y]∧
      Recurs d (pairedProper (P++[(run reg v.1 n,y)]) []) (P.length+1) := by
  classical
  let x:=run reg v.1 n
  let G:Finset Ω:=(Finset.range n).image (fun i=>run reg v.2 (i+1))
  let Good (y:Ω):Prop:=Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [x] [y]
  let Tail (y:Ω):List Ω:=pairedProper (P++[(x,y)]) []
  by_contra! bad
  have no (y:Ω) (hy:Good y):¬Recurs d (Tail y) (P.length+1):=
    fun R=>bad y hy R
  have get (y:G):∃ F:Finset Ω,(∀ z∈F,z<d)∧
    (Good y→∀ q<d,(∀ z∈F,z<q)→¬Fact (Tail y++[q]) (P.length+1)):=by
    by_cases g:Good y
    · have R:=no y g
      unfold Recurs at R
      push Not at R
      obtain ⟨F,L,K⟩:=R
      exact ⟨F,L,fun _ q h Q=>K q h Q⟩
    exact ⟨∅,by simp,fun H=>(g H).elim⟩
  choose tests specs using get
  let F:=G.attach.biUnion tests
  have FD:∀ z∈F,z<d:=by
    intro z hz
    obtain ⟨y,_,J⟩:=Finset.mem_biUnion.mp hz
    exact (specs y).1 _ J
  obtain ⟨q,qd,Fq,T⟩:=Rec F FD
  obtain ⟨L,R,D⟩:=paired_req_iff.mp Req
  have xq:x<q:=(R _ V).trans (before_last T _ (by simp [pairedProper,List.mem_map_of_mem V]))
  have Rq:ReqAt (pairedProper P []++[q]) P.length [x]:=
    paired_req_iff.mpr ⟨L,R,xq⟩
  have suit:Suitable (pairedProper P []++[q]) P.length:=⟨by simp [paired_empty_length],wide⟩
  obtain ⟨y,A,B⟩:=fact_steps q _ _ T suit x Rq
  rw [paired_extend] at B
  have E:=(answer_one_iff (paired_empty_length (P:=P))).mp A
  have vy:v.2<y:=E.1 _ (by simp [pairedProper,List.mem_map_of_mem V])
  have gy:y∈G:=completed_finite_band reg V n vy B
  let z:G:=⟨y,gy⟩
  have good:Good y:=(answer_one_iff (paired_empty_length (P:=P))).mpr
    ⟨E.1,E.2.1.trans qd,E.2.2⟩
  have high:∀ z'∈tests z,z'<q:=fun z' hz=>Fq _ (Finset.mem_biUnion.mpr
    ⟨z,Finset.mem_attach _ _,hz⟩)
  exact (specs z).2 good q qd high B

#print axioms finite_distance_reply_bound
#print axioms completed_finite_band
#print axioms recurrent_finite_request
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
