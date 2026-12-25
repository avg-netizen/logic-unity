import LogicUnity.CrossRepo.DotIClosurePositiveRepairProjection

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {p q r a b x y z:Ω} {P Q:List (Ω×Ω)}
variable {l n:ℕ} {W:List Ω}

/-- True reply monotonicity in the REQUEST, not a conjectural
pointwise least reply law. For stride at least three, once
one singleton request has a completed answer, every larger
request in the same gap has one. Complete the larger request
after the smaller one, then remove the earlier matched pair
using the newly proved full projection theorem. -/
theorem larger_request_from_completed_pair (L:3≤P.length)
    (ax:a<x)
    (R:ReqAt (pairedProper P []++[q]) P.length [x])
    (T:Fact (pairedProper (P++[(a,b)]) []++[q]) (P.length+1)) :
    ∃ y,Answer (BelowR Fact q) (pairedProper P []++[q]) P.length [x] [y]∧
      Fact (pairedProper (P++[(x,y)]) []++[q]) (P.length+1) := by
  let Q:=P++[(a,b)]
  have Qlen:Q.length=P.length+1:=by simp [Q]
  have T':Fact (pairedProper Q []++[q]) Q.length:=by simpa [Q,Qlen] using T
  obtain ⟨RL,RR,Rq⟩:=paired_req_iff.mp R
  have pw: (pairedProper Q []++[q]).Pairwise (· < ·):=(fact_shape T').1
  have xB:x<b:=by
    have right:= (List.pairwise_append.mp pw).1
    have between:∀ u∈P.map Prod.snd,u<b:=by
      have H:(Q.map Prod.snd).Pairwise (· < ·):=by
        exact (List.pairwise_append.mp (show (Q.map Prod.fst++Q.map Prod.snd).Pairwise (· < ·) by simpa [pairedProper] using right)).2.1
      simp only [Q,List.map_append,List.map_cons,List.map_nil] at H
      exact fun u hu=>(List.pairwise_append.mp H).2.2 _ hu _ (by simp)
    have pn:P≠[]:=by intro E;simp [E] at L
    let v:=P.head pn
    have vm:v∈P:=List.head_mem pn
    exact (RR _ vm).trans (between _ (List.mem_map_of_mem vm))
  have RQ:ReqAt (pairedProper Q []++[q]) Q.length [x]:=paired_req_iff.mpr
    ⟨fun v hv=>by
        rcases List.mem_append.mp hv with h|h
        · exact RL _ h
        · obtain rfl:=List.mem_singleton.mp h
          exact ax,
      fun v hv=>by
        rcases List.mem_append.mp hv with h|h
        · exact RR _ h
        · obtain rfl:=List.mem_singleton.mp h
          exact xB,
      Rq⟩
  have sq:Suitable (pairedProper Q []++[q]) Q.length:=
    ⟨by simp [paired_empty_length],by rw [Qlen];omega⟩
  obtain ⟨y,A,B⟩:=fact_steps q _ _ T' sq x RQ
  have QP:P.Sublist Q:=List.sublist_append_left _ _
  have Phead:P.head?=Q.head?:=by
    cases P with
    | nil=>simp at L
    | cons v tl=>simp [Q]
  have low:= (answer_one_iff (paired_empty_length (P:=Q))).mp A
  have even:Fact (pairedProper P [x]++[y]) (P.length+1):=
    even_matched_projection QP L Phead (by rw [←paired_intermediate];exact low.2.2)
  have AP:Answer (BelowR Fact q) (pairedProper P []++[q]) P.length [x] [y]:=
    (answer_one_iff (paired_empty_length (P:=P))).mpr
      ⟨fun z hz=>low.1 _ ((paired_sublist (M:=[]) QP).subset hz),low.2.1,
        by rw [paired_intermediate];exact even⟩
  have full:Fact (pairedProper (Q++[(x,y)]) []++[q]) (Q++[(x,y)]).length:=by
    rw [←paired_extend]
    simpa using B
  have sub:(P++[(x,y)]).Sublist (Q++[(x,y)]):=QP.append (List.Sublist.refl _)
  have h:(P++[(x,y)]).head?=(Q++[(x,y)]).head?:=by
    cases P with
    | nil=>simp at L
    | cons v tl=>simp [Q]
  have last:(P++[(x,y)]).getLast?=(Q++[(x,y)]).getLast?:=by simp
  exact ⟨y,AP,by simpa using full_matched_projection sub (by simp;omega) h last full⟩

/-- Represent every ordinary suitable proper list as its paired
form, preserving the exact native stride. -/
theorem paired_representation (len:W.length=2*l) :
    ∃ P:List (Ω×Ω),P.length=l∧pairedProper P []=W := by
  have pairs : ∀ L R:List Ω,L.length=R.length→
      ∃ P:List (Ω×Ω),P.length=L.length∧P.map Prod.fst=L∧P.map Prod.snd=R:=by
    intro L
    induction L with
    | nil=>
      intro R equal
      have eq:R=[]:=List.length_eq_zero_iff.mp equal.symm
      exact ⟨[],by simp [eq]⟩
    | cons u L ih=>
      intro R equal
      cases R with
      | nil=>simp at equal
      | cons v R=>
        have E:L.length=R.length:=by simpa using equal
        obtain ⟨P,n,H,J⟩:=ih R E
        exact ⟨(u,v)::P,by simp [n,H,J]⟩
  have tlen:(W.take l).length=l:=by simp [len];omega
  have dlen:(W.drop l).length=l:=by simp [len];omega
  obtain ⟨P,n,L,R⟩:=pairs (W.take l) (W.drop l) (tlen.trans dlen.symm)
  exact ⟨P,n.trans tlen,by simp [pairedProper,L,R]⟩

/-- Arbitrary-width source list version of request monotonicity. -/
theorem larger_request_from_completed (len:W.length=2*l) (wide:3≤l)
    (ax:a<x) (R:ReqAt (W++[q]) l [x])
    (T:Fact (extendPair W l a b++[q]) (l+1)) :
    ∃ y,Answer (BelowR Fact q) (W++[q]) l [x] [y]∧
      Fact (extendPair W l x y++[q]) (l+1) := by
  obtain ⟨P,plen,eq⟩:=paired_representation len
  rw [←eq,←plen,paired_extend] at T
  rw [←eq,←plen] at R
  obtain ⟨y,A,B⟩:=larger_request_from_completed_pair (plen.symm ▸ wide) ax R T
  rw [←paired_extend] at B
  exact ⟨y,by rwa [eq,plen] at A,by rwa [eq,plen] at B⟩

/-- EXACT minimum-request test with ACTUAL true child, not the
unchecked assertion that an infinite minimum-only path suffices.
For any suitable row of stride at least three, a valid least
request with a complete answer guarantees completion for
every request. Hence a negative row with Basic true always
has its very first request blocked. -/
theorem fact_from_least_completed (len:W.length=2*l) (wide:3≤l)
    (B:Basic (BelowR Fact q) q (W++[q]) l)
    (least:∀ x,ReqAt (W++[q]) l [x]→a≤x)
    (T:Answer (BelowR Fact q) (W++[q]) l [a] [b])
    (Q:Fact (extendPair W l a b++[q]) (l+1)) :
    Fact (W++[q]) l := by
  let Family:List Ω→ℕ→Prop:=fun V n=>Fact (V++[q]) n∨(V=W∧n=l)
  apply single_coinduct (P:=Family) ?_ ?_ (.inr ⟨rfl,rfl⟩)
  · intro V n H s x R
    rcases H with T'|⟨rfl,rfl⟩
    · obtain ⟨y,A,L⟩:=fact_steps q V n T' s x R
      exact ⟨y,A,.inl L⟩
    rcases (least x R).eq_or_lt with eq|lt
    · subst x
      exact ⟨b,T,.inl Q⟩
    obtain ⟨y,A,L⟩:=larger_request_from_completed len wide lt R Q
    exact ⟨y,A,.inl L⟩
  · intro V n H
    rcases H with T'|⟨rfl,rfl⟩
    · exact (fact_unfold (by simp) T').1
    exact B

theorem least_request_blocked (len:W.length=2*l) (wide:3≤l)
    (B:Basic (BelowR Fact q) q (W++[q]) l)
    (N:¬Fact (W++[q]) l) :
    ∃ a,ReqAt (W++[q]) l [a] ∧
      (∀ x,ReqAt (W++[q]) l [x]→a≤x)∧
      ∀ y,Answer (BelowR Fact q) (W++[q]) l [a] [y]→
        ¬Fact (extendPair W l a y++[q]) (l+1) := by
  classical
  let A:={x:Ω|ReqAt (W++[q]) l [x]}
  have ne:A.Nonempty:=by
    by_contra no
    apply N
    let Fam:List Ω→ℕ→Prop:=fun V n=>V=W∧n=l
    refine single_coinduct (P:=Fam) ?_ ?_ ⟨rfl,rfl⟩
    · rintro V n ⟨rfl,rfl⟩ s x R
      exact (no ⟨x,R⟩).elim
    rintro V n ⟨rfl,rfl⟩
    exact B
  let a:=wellFounded_lt.min A ne
  have R:a∈A:=wellFounded_lt.min_mem A ne
  have least:∀ x,ReqAt (W++[q]) l [x]→a≤x:=fun _ H=>wellFounded_lt.min_le (s:=A) H
  exact ⟨a,R,least,fun y A' Q=>N (fact_from_least_completed len wide B least A' Q)⟩

#print axioms larger_request_from_completed_pair
#print axioms paired_representation
#print axioms larger_request_from_completed
#print axioms fact_from_least_completed
#print axioms least_request_blocked
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
