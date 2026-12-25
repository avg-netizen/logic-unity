import LogicUnity.CrossRepo.DotIClosureCorePredecessorFiniteFan

/-! Exact least roof of an arbitrary suitable row with an exhaustive
nonempty finite gap. The ordinal criterion is the least final answer
of an actual full completion, not a numerical finite search. -/
namespace LogicUnity.CrossRepo.DotIClosureCorePredecessor
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosurePositiveRepair DotIClosureTerminalGame
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {P:List (Ω×Ω)} {us ys:List Ω} {q y:Ω}

private theorem zip_fst (h:us.length=ys.length):(us.zip ys).map Prod.fst=us:=by
  induction us generalizing ys with
  | nil => rfl
  | cons u U ih => 
    cases ys with
    | nil => simp at h
    | cons y Y => 
      have eq:U.length=Y.length:=by simp at h;omega
      change u::(U.zip Y).map Prod.fst=u::U
      rw [ih eq]

private theorem zip_snd (h:us.length=ys.length):(us.zip ys).map Prod.snd=ys:=by
  induction us generalizing ys with
  | nil => 
    cases ys with
    | nil => rfl
    | cons y Y => simp at h
  | cons u U ih => 
    cases ys with
    | nil => simp at h
    | cons y Y => 
      have eq:U.length=Y.length:=by simp at h;omega
      change y::(U.zip Y).map Prod.snd=y::Y
      rw [ih eq]

private theorem zip_len (h:us.length=ys.length):(us.zip ys).length=us.length:=by
  have E:=congrArg List.length (zip_fst h)
  simpa using E

/-- Extract the full dictionary from the actual Answer and continuation
of the original row. The request is exhaustive, not an arbitrary sample. -/
theorem dictionary_of_full_answer (h:∀ x,PairGap P x q → x∈us)
    (une:us≠[])
    (A:Answer (BelowR Fact q) (pairedProper P []++[q]) P.length us ys)
    (B:Fact (fList (pairedProper P []++[q]) us ys P.length) (P.length+us.length)) :
    ExhaustiveFan P (us.zip ys) q := by
  let D:=us.zip ys
  have lens:us.length=ys.length:=A.1.symm
  have df:D.map Prod.fst=us:=zip_fst lens
  have ds:D.map Prod.snd=ys:=zip_snd lens
  have dl:D.length=us.length:=zip_len lens
  have dn:D≠[]:=by intro E;rw [E,List.length_nil] at dl;exact une (List.length_eq_zero_iff.mp dl.symm)
  have L:P.length≤(pairedProper P []).length:=by rw [paired_empty_length];omega
  have drop2:(pairedProper P []++[q]).drop (2*P.length)=[q]:=by rw [←paired_empty_length (P:=P),List.drop_left]
  have fullEq:fList (pairedProper P []++[q]) us ys P.length=pairedProper (P++D) []++[q]:=by
    unfold fList
    rw [List.take_append_of_le_length L,paired_take,List.drop_append_of_le_length L,paired_drop,List.dropLast_concat,drop2]
    simp only [pairedProper,List.map_append,List.append_nil,df,ds,List.append_assoc]
  refine ⟨dn,?_,?_,?_⟩
  · rw [←fullEq,List.length_append,dl];exact B
  · intro x hx
    have m:x∈D.map Prod.fst:=df.symm ▸ h _ hx
    obtain ⟨v,hv,E⟩:=List.mem_map.mp m
    exact ⟨v,hv,E⟩
  · intro j hj
    change j < D.length at hj
    have ju:j < us.length:=by omega
    have jy:j < ys.length:=by omega
    have ef:(D.take j).map Prod.fst=us.take j:=by rw [List.map_take,df]
    have es:(D.take j).map Prod.snd=ys.take j:=by rw [List.map_take,ds]
    have xf:D[j].1=us[j]'ju:=by
      have k:=congrArg (fun l:List Ω => l[j]?) df
      rw [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem ju,Option.map_some,Option.some.injEq] at k
      exact k
    have yf:D[j].2=ys[j]'jy:=by
      have k:=congrArg (fun l:List Ω => l[j]?) ds
      rw [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem jy,Option.map_some,Option.some.injEq] at k
      exact k
    have eq:kList (pairedProper P []++[q]) us ys P.length j=
      pairedProper (P++D.take j) [D[j].1]++[D[j].2]:=by
      unfold kList
      rw [List.take_append_of_le_length L,paired_take,List.drop_append_of_le_length L,paired_drop,List.dropLast_concat]
      rw [List.take_succ_eq_append_getElem ju,List.take_succ_eq_append_getElem jy]
      simp only [pairedProper,List.map_append,ef,es,xf,yf,List.append_assoc,List.cons_append,List.nil_append]
    have t:=A.2.2.2 j ju
    rw [eq] at t
    change Fact (pairedProper (P++D.take j) [D[j].1]++[D[j].2]) ((P++D.take j).length+1)
    rw [List.length_append,List.length_take,Nat.min_eq_left hj.le]
    exact t.1 

def FullGap (P:List (Ω×Ω)) (us:List Ω):Prop :=
  us≠[] ∧ us.Pairwise (· < ·) ∧
    ∀ x,x∈us ↔ (∀ v∈P,v.1 < x)∧(∀ v∈P,x < v.2)

theorem fullGap_request (L:3≤P.length) (G:FullGap P us)
    (T:Fact (pairedProper P []++[q]) P.length) :
    ReqAt (pairedProper P []++[q]) P.length us ∧ ∀ x,PairGap P x q → x∈us := by
  have ns:P≠[]:=by intro e;simp [e] at L
  have len:P.length≤(pairedProper P []).length:=by rw [paired_empty_length];omega
  refine ⟨⟨G.1,G.2.1,?_⟩,fun x h => (G.2.2 x).mpr ⟨h.1,h.2.1⟩⟩
  intro u hu
  have ⟨ll,rr⟩:=(G.2.2 u).mp hu
  rw [List.take_append_of_le_length len,paired_take,List.drop_append_of_le_length len,paired_drop]
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
    exact ll _ hv
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
      exact rr _ hv
    obtain rfl:=List.mem_singleton.mp hx
    let v:=P.head ns
    have hv:v∈P:=List.head_mem ns
    have hp:v.2∈pairedProper P []:=by
      unfold pairedProper
      exact List.mem_append_right _ (List.mem_map_of_mem hv)
    exact (rr _ hv).trans (before_last T _ hp)

def FullReplyEnds (P:List (Ω×Ω)) (us:List Ω) : Set Ω :=
  {y | ∃ q ys, Fact (pairedProper P []++[q]) P.length ∧
     Answer (BelowR Fact q) (pairedProper P []++[q]) P.length us ys ∧
     Fact (fList (pairedProper P []++[q]) us ys P.length) (P.length+us.length) ∧
     ys.getLast?=some y}

include reg in
theorem full_reply_lower_bound (G:FullGap P us) (L:3≤P.length)
    (T:Fact (pairedProper P []++[q]) P.length) :
    ∃ y∈FullReplyEnds P us,y < q := by
  have req:=(fullGap_request L G T).1
  have su:Suitable (pairedProper P []++[q]) P.length:=⟨by simp [paired_empty_length],by omega⟩
  obtain ⟨ys,A,B⟩:=(fact_unfold (c:=q) (by simp) T).2 su us req
  have ne:ys≠[]:=by intro E;have e:=A.1;rw [E,List.length_nil] at e;exact G.1 (List.length_eq_zero_iff.mp e.symm)
  let y:=ys.getLast ne
  have h:=A.2.2.1 _ (List.getLast_mem ne)
  have pos: q∈(pairedProper P []++[q]).drop (2*P.length):=by
    rw [←paired_empty_length (P:=P),List.drop_left];simp
  exact ⟨y,⟨q,ys,T,A,B,List.getLast?_eq_some_getLast ne⟩,h.2 _ pos⟩

include reg in
theorem roof_of_full_reply (G:FullGap P us) (L:3≤P.length)
    (Y:y∈FullReplyEnds P us) : Fact (pairedProper P []++[stepUp reg y]) P.length := by
  obtain ⟨q,ys,T,A,B,endY⟩:=Y
  let D:=us.zip ys
  have F:ExhaustiveFan P D q:=dictionary_of_full_answer (fullGap_request L G T).2 G.1 A B
  have ne:ys≠[]:=by intro E;rw [E] at endY;contradiction
  have eqY:ys.getLast ne=y:=by rw [List.getLast?_eq_some_getLast ne,Option.some.injEq] at endY;exact endY
  have endD:(D.getLast F.nonempty).2=y:=by
    have df:D.map Prod.snd=ys:=zip_snd A.1.symm
    have mn:(D.map Prod.snd)≠[]:=by simpa using F.nonempty
    have h: (D.map Prod.snd).getLast?=some y:=by rwa [df]
    rw [List.getLast?_eq_some_getLast mn,List.getLast_map,Option.some.injEq] at h
    exact h
  simpa only [endD] using exhaustive_fan_minimum reg L F

include reg in
/-- The least successful roof is exactly one successor above
the least final response of an actual full finite completion. -/
theorem exact_finite_gap_roof (G:FullGap P us) (L:3≤P.length)
    (existsRoof:∃ q,Fact (pairedProper P []++[q]) P.length) :
    ∃ y∈FullReplyEnds P us,
      (∀ x∈FullReplyEnds P us,y≤x) ∧
      Fact (pairedProper P []++[stepUp reg y]) P.length ∧
      ∀ q,Fact (pairedProper P []++[q]) P.length → stepUp reg y≤q := by
  obtain ⟨q,T⟩:=existsRoof
  obtain ⟨y,hy,_⟩:=full_reply_lower_bound reg G L T
  let m:=wellFounded_lt.min (FullReplyEnds P us) ⟨y,hy⟩
  have mem:m∈FullReplyEnds P us:=wellFounded_lt.min_mem _ _
  refine ⟨m,mem,fun _ h => wellFounded_lt.min_le h,roof_of_full_reply reg G L mem,?_⟩
  intro q T
  obtain ⟨z,hz,zq⟩:=full_reply_lower_bound reg G L T
  exact le_of_not_gt fun lt => (cov_step reg m).2 ((wellFounded_lt.min_le hz).trans_lt zq) lt

#print axioms dictionary_of_full_answer
#print axioms exact_finite_gap_roof
end LogicUnity.CrossRepo.DotIClosureCorePredecessor
