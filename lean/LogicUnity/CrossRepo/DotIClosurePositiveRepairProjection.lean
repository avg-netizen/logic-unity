import LogicUnity.CrossRepo.DotIClosurePositiveRepairMatched

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {p q r a b x y:Ω} {P Q:List (Ω×Ω)} {M:List Ω}
variable {l n:ℕ} {W:List Ω}

theorem paired_empty_length : (pairedProper P []).length=2*P.length := by
  simpa using paired_length (P:=P) (M:=[])

theorem paired_take : (pairedProper P []).take P.length=P.map Prod.fst := by
  unfold pairedProper
  simp only [List.append_nil]
  have E:(P.map Prod.fst).length=P.length:=by simp
  rw [←E,List.take_left]

theorem paired_drop : (pairedProper P []).drop P.length=P.map Prod.snd := by
  unfold pairedProper
  simp only [List.append_nil]
  have E:(P.map Prod.fst).length=P.length:=by simp
  rw [←E,List.drop_left]

theorem paired_extend : extendPair (pairedProper P []) P.length x y =
    pairedProper (P++[(x,y)]) [] := by
  simp only [extendPair,expand,paired_take,paired_drop,pairedProper,List.map_append,
    List.map_cons,List.map_nil,List.append_nil]
  simp [List.append_assoc]

theorem paired_intermediate : extendPair (pairedProper P []) P.length x y =
    pairedProper P [x]++[y] := by
  simp [extendPair,expand,paired_take,paired_drop,pairedProper,List.append_assoc]

def PairGap (P:List (Ω×Ω)) (x q:Ω) : Prop :=
  (∀ v∈P,v.1<x)∧(∀ v∈P,x<v.2)∧x<q

theorem paired_req_iff : ReqAt (pairedProper P []++[q]) P.length [x] ↔
    PairGap P x q := by
  have L:P.length≤(pairedProper P []).length:=by rw [paired_empty_length];omega
  unfold ReqAt PairGap
  simp only [List.cons_ne_self,List.pairwise_singleton,true_and,List.mem_singleton,forall_eq]
  rw [List.take_append_of_le_length L,List.drop_append_of_le_length L,paired_take,paired_drop]
  constructor
  · intro H
    exact ⟨fun v hv=>H.2.1 _ (List.mem_map_of_mem hv),
      fun v hv=>H.2.2 _ (List.mem_append_left _ (List.mem_map_of_mem hv)),
      H.2.2 _ (by simp)⟩
  · rintro ⟨H,J,K⟩
    refine ⟨by simp,⟨?_,?_⟩⟩
    · intro z hz
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
      exact H _ hv
    · intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
        exact J _ hv
      exact (List.mem_singleton.mp hz).symm ▸ K

/-- A matched subrow retaining the outer paired head and last
pair has exactly the same request gap as the source. -/
theorem paired_req_lift (S:Q.Sublist P) (ne:Q≠[])
    (H:Q.head?=P.head?) (L:Q.getLast?=P.getLast?)
    (pw:(pairedProper P []).Pairwise (· < ·))
    (R:ReqAt (pairedProper Q []++[q]) Q.length [x]) :
    ReqAt (pairedProper P []++[q]) P.length [x] := by
  have pn:P≠[]:=fun E=>ne (List.sublist_nil.mp (E ▸ S))
  let h:=P.head pn
  let v:=P.getLast pn
  have hP:P.head?=some h:=List.head?_eq_some_head pn
  have lP:P.getLast?=some v:=List.getLast?_eq_some_getLast pn
  have hQ:Q.head?=some h:=H.trans hP
  have lQ:Q.getLast?=some v:=L.trans lP
  have hmem:h∈Q:=List.mem_of_head? hQ
  have lmem:v∈Q:=List.mem_of_getLast? lQ
  obtain ⟨LQ,RQ,xq⟩:=paired_req_iff.mp R
  have left:(P.map Prod.fst).Pairwise (· < ·):=by
    exact (List.pairwise_append.mp (show (P.map Prod.fst++P.map Prod.snd).Pairwise (· < ·)
      by simpa [pairedProper] using pw)).1
  have right:(P.map Prod.snd).Pairwise (· < ·):=by
    exact (List.pairwise_append.mp (show (P.map Prod.fst++P.map Prod.snd).Pairwise (· < ·)
      by simpa [pairedProper] using pw)).2.1
  apply paired_req_iff.mpr
  refine ⟨?_,?_,xq⟩
  · intro z hz
    have Z:z.1∈P.map Prod.fst:=List.mem_map_of_mem hz
    obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp Z
    have E:(P.map Prod.fst).getLast (by simpa using pn)=v.1:=by simp [v,List.getLast_map]
    have pp:0<P.length:=by cases P <;> simp_all
    have le:z.1≤v.1:=by
      rw [←e,←E,List.getLast_eq_getElem (by simpa using pn)]
      exact low_of_at left (by simp;omega)
        (by omega) le_rfl
    exact le.trans_lt (LQ _ lmem)
  · intro z hz
    have Z:z.2∈P.map Prod.snd:=List.mem_map_of_mem hz
    obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp Z
    have E:(P.map Prod.snd).head (by simpa using pn)=h.2:=by simp [h,List.head_map]
    have le:h.2≤z.2:=by
      rw [←e,←E,List.head_eq_getElem (by simpa using pn)]
      exact low_of_at right hi (Nat.zero_le _) le_rfl
    exact (RQ _ hmem).trans_le le

/-- Arbitrary-width exact paired projection for suitable rows
of stride AT LEAST THREE. The first and last matched pairs
are retained so the request gap does not grow. Every new
response is a genuine lower Fact, not an assumed closure of
the projection relation. -/
theorem full_matched_projection (S:Q.Sublist P) (L:3≤Q.length)
    (head:Q.head?=P.head?) (last:Q.getLast?=P.getLast?)
    (T:Fact (pairedProper P []++[q]) P.length) :
    Fact (pairedProper Q []++[q]) Q.length := by
  let Family : List Ω→ℕ→Prop := fun V m=>∃ Q P:List (Ω×Ω),
    V=pairedProper Q []∧m=Q.length∧Q.Sublist P∧3≤Q.length∧
    Q.head?=P.head?∧Q.getLast?=P.getLast?∧Fact (pairedProper P []++[q]) P.length
  apply single_coinduct (P:=Family) ?_ ?_ ⟨Q,P,rfl,rfl,S,L,head,last,T⟩
  · intro V m J s x R
    obtain ⟨Q,P,rfl,rfl,S,L,H,E,T⟩:=J
    have pn:Q≠[]:=by intro e;simp [e] at L
    have pw:(pairedProper P []).Pairwise (· < ·):=(List.pairwise_append.mp (fact_shape T).1).1
    have RP:=paired_req_lift S pn H E pw R
    have sP:Suitable (pairedProper P []++[q]) P.length:=⟨by simp [paired_empty_length],
      by have := S.length_le;omega⟩
    obtain ⟨y,A,D⟩:=fact_steps q _ _ T sP x RP
    have AP:=(answer_one_iff (paired_empty_length (P:=P))).mp A
    have Eeven:Fact (pairedProper Q [x]++[y]) (Q.length+1):=
      even_matched_projection S L H (by rw [←paired_intermediate];exact AP.2.2)
    have AQ:Answer (BelowR Fact q) (pairedProper Q []++[q]) Q.length [x] [y]:=
      (answer_one_iff (paired_empty_length (P:=Q))).mpr
        ⟨fun z hz=>AP.1 _ ((paired_sublist (M:=[]) S).subset hz),AP.2.1,
          by rwa [paired_intermediate]⟩
    refine ⟨y,AQ, Q++[(x,y)],P++[(x,y)],paired_extend,by simp,
      S.append (List.Sublist.refl _),by simp <;> omega,?_,?_,?_⟩
    · have pn':P≠[]:=fun e=>pn (List.sublist_nil.mp (e ▸ S))
      obtain ⟨v,tQ,eQ⟩:=List.exists_cons_of_ne_nil pn
      obtain ⟨w,tP,eP⟩:=List.exists_cons_of_ne_nil pn'
      rw [eQ,eP] at H ⊢
      simpa using H
    · simp
    · rw [←paired_extend]
      simpa using D
  · intro V m J
    obtain ⟨Q,P,rfl,rfl,S,L,H,E,T⟩:=J
    have ne:Q≠[]:=by intro E;simp [E] at L
    let v:=Q.head ne
    have vh:Q.head?=some v:=List.head?_eq_some_head ne
    have ph:P.head?=some v:=H.symm.trans vh
    have hP:=paired_head (M:=[]) ph
    have hQ:=paired_head (M:=[]) vh
    have pwP:(pairedProper P []).Pairwise (· < ·):=(List.pairwise_append.mp (fact_shape T).1).1
    have pwQ:=pwP.sublist (paired_sublist (M:=[]) S)
    have B:=(fact_unfold (c:=q) (by simp) T).1
    have reflP:Refl (BelowR Fact q) (pairedProper P []) q (P.length+([ ]:List Ω).length):=by simpa using B.2.1
    have PR: PRefl v.1 q P:=(prefl_iff hP pwP).mpr reflP
    have QR:=PR.sublist S
    have reflQ:=(prefl_iff hQ pwQ).mp QR
    refine ⟨⟨(fact_shape T).1.sublist ((paired_sublist (M:=[]) S).append (List.Sublist.refl [q])),
      by omega,by simp [paired_empty_length];omega⟩,by simpa using reflQ,?_⟩
    intro e len
    simp [paired_empty_length] at len
    omega

#print axioms paired_req_iff
#print axioms paired_req_lift
#print axioms full_matched_projection
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
