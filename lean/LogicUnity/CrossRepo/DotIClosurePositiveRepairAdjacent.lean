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

/-- Actual prescribed pins transfer adjacency from left to
right: any strict gap on the right could be loaded into the
reflecting test and would contradict adjacency on the left. -/
theorem paired_adjacency {v w:Ω×Ω} (T:Fact (pairedProper P []++[q]) P.length)
    (V:v∈P) (H:w∈P) (adj:v.1⋖w.1) : v.2⋖w.2 := by
  classical
  have ne:P≠[]:=by intro e;simp [e] at V
  let h:=P.head ne
  have hd:=paired_head (M:=[]) (List.head?_eq_some_head ne)
  have pw: (pairedProper P []).Pairwise (· < ·):=(List.pairwise_append.mp (fact_shape T).1).1
  have refl:Refl (BelowR Fact q) (pairedProper P []) q (P.length+([ ]:List Ω).length):=by
    simpa using (fact_unfold (by simp) T).1.2.1
  have PR: PRefl h.1 q P:=(prefl_iff hd pw).mpr refl
  have vq:v.2<q:=before_last T _ (by simp [pairedProper,List.mem_map_of_mem V])
  have wq:w.2<q:=before_last T _ (by simp [pairedProper,List.mem_map_of_mem H])
  have vw:v.2<w.2:=by
    obtain ⟨f,M,fix,pin,keep⟩:=PR {v.2,w.2} (by simp [vq,wq])
    have fv:=pin v V (by simp)
    have fw:=pin w H (by simp)
    rcases lt_trichotomy v.2 w.2 with l|e|l
    · exact l
    · exact (adj.lt.ne (fv.symm.trans ((congrArg f e).trans fw))).elim
    exact (adj.lt.not_ge ((fw.symm.trans_lt (M _ (by simp) _ (by simp) l)).trans_eq fv).le).elim
  refine ⟨vw,?_⟩
  intro z vz zw
  obtain ⟨f,M,fix,pin,keep⟩:=PR {v.2,w.2,z} (by simp [vq,wq,zw.trans wq])
  have fv:=pin v V (by simp)
  have fw:=pin w H (by simp)
  exact adj.2 (fv.symm.trans_lt (M _ (by simp) _ (by simp) vz))
    ((M _ (by simp) _ (by simp) zw).trans_eq fw)

include reg in
theorem adjacent_reply_unique {v:Ω×Ω} (V:v∈P)
    (T:Fact (pairedProper (P++[(stepUp reg v.1,y)]) []++[q]) (P.length+1)) :
    y=stepUp reg v.2 := by
  have T':Fact (pairedProper (P++[(stepUp reg v.1,y)]) []++[q]) (P++[(stepUp reg v.1,y)]).length:=by simpa using T
  have A:=paired_adjacency T' (List.mem_append_left _ V)
    (show (stepUp reg v.1,y)∈P++[(stepUp reg v.1,y)] by simp) (cov_step reg v.1)
  exact (le_of_not_gt (fun H=>A.2 (cov_step reg v.2).1 H)).antisymm
    (le_of_not_gt (fun H=>(cov_step reg v.2).2 A.1 H))

theorem paired_last_left_bound (ne:P≠[]) (pw:(pairedProper P []).Pairwise (· < ·)) :
    ∀ z∈P,z.1≤(P.getLast ne).1 := by
  intro z hz
  have left:(P.map Prod.fst).Pairwise (· < ·):=
    (List.pairwise_append.mp (show (P.map Prod.fst++P.map Prod.snd).Pairwise (· < ·)
      by simpa [pairedProper] using pw)).1
  have Z:z.1∈P.map Prod.fst:=List.mem_map_of_mem hz
  obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp Z
  have E:(P.map Prod.fst).getLast (by simpa using ne)=(P.getLast ne).1:=by simp [List.getLast_map]
  have pn:0<P.length:=by cases P <;> simp_all
  rw [←e,←E,List.getLast_eq_getElem (by simpa using ne)]
  exact low_of_at left (by simp;omega) (by omega) le_rfl

/-- Exact minimum request and forced minimum reply at a
recurrent native row. The SAME child is recurrent at the
limit, regardless of how the source chose its replies. -/
theorem recurrent_adjacent_step (ne:P≠[]) (wide:2≤P.length)
    (v:Ω×Ω) (last:P.getLast?=some v)
    (Rec:Recurs d (pairedProper P []) P.length)
    (Req:ReqAt (pairedProper P []++[d]) P.length [stepUp reg v.1]) :
    Answer (BelowR Fact d) (pairedProper P []++[d]) P.length
      [stepUp reg v.1] [stepUp reg v.2]∧
    Recurs d (pairedProper (P++[(stepUp reg v.1,stepUp reg v.2)]) [])
      (P.length+1) := by
  classical
  have V:v∈P:=List.mem_of_getLast? last
  obtain ⟨HL,HR,Hd⟩:=paired_req_iff.mp Req
  have supplied (F:Finset Ω) (FL:∀ z∈F,z<d) :
      ∃ q,q<d∧(∀ z∈F,z<q)∧
      Answer (BelowR Fact q) (pairedProper P []++[q]) P.length [stepUp reg v.1] [stepUp reg v.2]∧
      Fact (pairedProper (P++[(stepUp reg v.1,stepUp reg v.2)]) []++[q]) (P.length+1) := by
    obtain ⟨q,qd,Fq,T⟩:=Rec F FL
    have aq:stepUp reg v.1<q:=(HR _ V).trans (before_last T _ (by
      simp [pairedProper,List.mem_map_of_mem V]))
    have Rq:ReqAt (pairedProper P []++[q]) P.length [stepUp reg v.1]:=
      paired_req_iff.mpr ⟨HL,HR,aq⟩
    have suit:Suitable (pairedProper P []++[q]) P.length:=
      ⟨by simp [paired_empty_length],wide⟩
    obtain ⟨y,A,B⟩:=fact_steps q _ _ T suit _ Rq
    rw [paired_extend] at B
    have eq:=adjacent_reply_unique reg V B
    exact ⟨q,qd,Fq,eq ▸ A,eq ▸ B⟩
  obtain ⟨q,qd,_,A,T⟩:=supplied ∅ (by simp)
  have E:=(answer_one_iff (paired_empty_length (P:=P))).mp A
  exact ⟨(answer_one_iff (paired_empty_length (P:=P))).mpr
    ⟨E.1,E.2.1.trans qd,E.2.2⟩,fun F FL=>by
      obtain ⟨q,qd,H,_,T⟩:=supplied F FL
      exact ⟨q,qd,H,T⟩⟩

include reg in
/-- A recurrent row always supports its least request, as a
recurring full child, whenever the gap is nonempty. This does
not use a uniform choice of arbitrary replies. -/
theorem recurrent_min_step (wide:2≤P.length)
    (Rec:Recurs d (pairedProper P []) P.length)
    (Req:∃ x,ReqAt (pairedProper P []++[d]) P.length [x]) :
    ∃ a b,ReqAt (pairedProper P []++[d]) P.length [a]∧
      (∀ x,ReqAt (pairedProper P []++[d]) P.length [x]→a≤x)∧
      Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [a] [b]∧
      Recurs d (pairedProper (P++[(a,b)]) []) (P.length+1) := by
  have ne:P≠[]:=by intro e;simp [e] at wide
  let v:=P.getLast ne
  have V:v∈P:=List.getLast_mem ne
  obtain ⟨x,Rx⟩:=Req
  obtain ⟨L,R,D⟩:=paired_req_iff.mp Rx
  have le:stepUp reg v.1≤x:=le_of_not_gt ((cov_step reg v.1).2 (L _ V))
  have Pord:(pairedProper P []).Pairwise (· < ·):=
    (List.pairwise_append.mp Rec.shape.1).1
  have R':ReqAt (pairedProper P []++[d]) P.length [stepUp reg v.1]:=
    paired_req_iff.mpr ⟨fun z hz=>(paired_last_left_bound ne Pord _ hz).trans_lt
      (cov_step reg v.1).1,fun z hz=>le.trans_lt (R _ hz),le.trans_lt D⟩
  obtain ⟨A,B⟩:=recurrent_adjacent_step reg ne wide v (List.getLast?_eq_some_getLast ne) Rec R'
  refine ⟨stepUp reg v.1,stepUp reg v.2,R',?_ ,A,B⟩
  intro x Rx
  exact le_of_not_gt ((cov_step reg v.1).2 ((paired_req_iff.mp Rx).1 _ V))

#print axioms paired_adjacency
#print axioms adjacent_reply_unique
#print axioms recurrent_adjacent_step
#print axioms recurrent_min_step
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
