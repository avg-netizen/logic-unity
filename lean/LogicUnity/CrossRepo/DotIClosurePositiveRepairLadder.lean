import LogicUnity.CrossRepo.DotIClosurePositiveRepairAnswerLimit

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

/-- Project a stable completed request to a matched subrow.
The earlier head is retained and the new pair is last in
both rows; no independent selection of the reply is used. -/
theorem stable_paired_project (S:P.Sublist Q) (wide:3≤P.length)
    (head:P.head?=Q.head?)
    (R:StableOne d (pairedProper Q []) Q.length x y) :
    StableOne d (pairedProper P []) P.length x y := by
  have E:=(answer_one_iff (paired_empty_length (P:=Q))).mp R.1
  have even:Fact (pairedProper P [x]++[y]) (P.length+1):=
    even_matched_projection S wide head (by rw [←paired_intermediate];exact E.2.2)
  refine ⟨(answer_one_iff (paired_empty_length (P:=P))).mpr
    ⟨fun z hz=>E.1 _ ((paired_sublist (M:=[]) S).subset hz),E.2.1,by
      rwa [paired_intermediate]⟩,?_⟩
  have pn:P≠[]:=by intro e;simp [e] at wide
  have qn:Q≠[]:=fun e=>pn (List.sublist_nil.mp (e ▸ S))
  have H:(P++[(x,y)]).head?=(Q++[(x,y)]).head?:=by
    obtain ⟨v,tl,E⟩:=List.exists_cons_of_ne_nil pn
    obtain ⟨w,ul,F⟩:=List.exists_cons_of_ne_nil qn
    rw [E,F] at head ⊢
    simpa using head
  have V:=R.2
  rw [paired_extend] at V ⊢
  simpa using recurrent_matched_projection (S.append (List.Sublist.refl [(x,y)]))
    (by simp;omega) H (by simp) (by simpa using V)

/-- A strictly cofinal sequence in a countable limit, starting
strictly above any prescribed earlier label. -/
theorem cofinal_above_limit (small:(Set.Iio x).Countable)
    (lim:∀ z,¬z⋖x) (ax:a<x) :
    ∃ A:ℕ→Ω,StrictMono A∧(∀ n,a<A n∧A n<x)∧
      ∀ t<x,∃ n,t<A n := by
  classical
  obtain ⟨g,eq⟩:=small.exists_eq_range ⟨a,ax⟩
  have low (n:ℕ):g n<x:=by
    change g n∈Set.Iio x
    rw [eq]
    exact Set.mem_range_self _
  have room:∀ z<x,∃ y,z<y∧y<x:=by
    intro z zx
    by_contra! no
    exact lim z ⟨zx,fun y zy yx=>(no y zy).not_gt yx⟩
  let T:={z:Ω // a<z∧z<x}
  have next (n:ℕ) (z:T):∃ w:T,max (g n) z.val<w.val:=by
    obtain ⟨w,L,wx⟩:=room _ (max_lt (low n) z.property.2)
    exact ⟨⟨w,(show a<z.val from z.property.1).trans ((le_max_right _ _).trans_lt L),wx⟩,L⟩
  choose adv advH using next
  obtain ⟨w,aw,wx⟩:=room _ ax
  let V:ℕ→T:=Nat.rec ⟨w,aw,wx⟩ adv
  refine ⟨fun n=>(V n).1,strictMono_nat_of_lt_succ (fun n=>
    (le_max_right _ _).trans_lt (advH n (V n))),fun n=>(V n).2,?_⟩
  intro t tx
  have m:t∈Set.range g:=eq ▸ (show t∈Set.Iio x from tx)
  obtain ⟨n,rfl⟩:=m
  exact ⟨n+1,(le_max_left _ _).trans_lt (advH n (V n))⟩

/-- Old right first pin is below every right coordinate of
any larger paired list with the same first pair. -/
theorem right_head_bound {h:Ω×Ω} (H:P.head?=some h)
    (pw:(pairedProper P []).Pairwise (·<·)) :
    ∀ v∈P,h.2≤v.2 := by
  have right:(P.map Prod.snd).Pairwise (·<·):=
    (List.pairwise_append.mp (show (P.map Prod.fst++P.map Prod.snd).Pairwise (·<·)
      by simpa [pairedProper] using pw)).2.1
  intro v hv
  have Z:v.2∈P.map Prod.snd:=List.mem_map_of_mem hv
  obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp Z
  have hh:(P.map Prod.snd).head?=some h.2:=by simp [List.head?_map,H]
  obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp hh
  rw [E] at right Z
  rcases List.mem_cons.mp Z with e|e
  · exact e.ge
  exact ((List.pairwise_cons.mp right).1 _ e).le

/-- At the globally first unstable WIDE request, every smaller
request is stable. Consequently ANY chosen increasing sequence
of smaller requests can be answered coherently by one infinite
ladder: every finite prefix of the inserted pairs is recurrent.
This is a single dependent-choice construction, not a family
of unrelated finite arrays. -/
theorem coherent_stable_ladder (wide:3≤P.length)
    (Rec:Recurs d (pairedProper P []) P.length)
    (h:Ω×Ω) (head:P.head?=some h)
    (R:ReqAt (pairedProper P []++[d]) P.length [x])
    (min:∀ y<x,∀ W l p,3≤l→¬SingleEscape d p W l y)
    {A:ℕ→Ω} (mono:StrictMono A) (below:∀ n,A n<x)
    (req:∀ n,ReqAt (pairedProper P []++[d]) P.length [A n]) :
    ∃ B:ℕ→Ω,StrictMono B∧
      (∀ n,Recurs d (pairedProper (P++((List.range n).map (fun i=>(A i,B i)))) [])
        (P.length+n))∧
      (∀ n,StableOne d (pairedProper P []) P.length (A n) (B n)) := by
  classical
  obtain ⟨left,right,xd⟩:=paired_req_iff.mp R
  have hm:h∈P:=List.mem_of_head? head
  have pne:P≠[]:=fun E=>by simp [E] at wide
  let State (n:ℕ):Type u:={L:List (Ω×Ω) //
    L.map Prod.fst=(List.range n).map A ∧
    Recurs d (pairedProper (P++L) []) (P++L).length}
  let start:State 0:=⟨[],by simp,by simpa using Rec⟩
  have extend (n:ℕ) (s:State n):
      ∃ y,StableOne d (pairedProper (P++s.val) []) (P++s.val).length (A n) y := by
    let Q:=P++s.val
    have Qh:Q.head?=some h:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp head
      simp [Q,e]
    have RQ:Recurs d (pairedProper Q []) Q.length:=s.property.2
    have PW:(pairedProper Q []).Pairwise (·<·):=(List.pairwise_append.mp RQ.shape.1).1
    obtain ⟨AnL,AnR,AnD⟩:=paired_req_iff.mp (req n)
    have ReqQ:ReqAt (pairedProper Q []++[d]) Q.length [A n]:=paired_req_iff.mpr
      ⟨fun v hv=>by
          rcases List.mem_append.mp hv with e|e
          · exact AnL _ e
          have H:v.1∈s.val.map Prod.fst:=List.mem_map_of_mem e
          rw [s.property.1] at H
          obtain ⟨i,hi,E⟩:=List.mem_map.mp H
          exact E ▸ mono (List.mem_range.mp hi),
        fun v hv=>(AnR _ hm).trans_le (right_head_bound Qh PW v hv),AnD⟩
    have wideQ:3≤Q.length:=by simp [Q];omega
    have suitable:Suitable (pairedProper Q []++[d]) Q.length:=
      ⟨by simp [paired_empty_length],by omega⟩
    by_contra! no
    exact min (A n) (below n) (pairedProper Q []) Q.length h.1 wideQ
      ⟨paired_head Qh,RQ,suitable,ReqQ,no⟩
  choose reply stable using extend
  let next (n:ℕ) (s:State n):State (n+1):=
    ⟨s.val++[(A n,reply n s)],
      by rw [List.map_append,s.property.1,List.range_succ];simp,
      by
        have J:=(stable n s).2
        rw [paired_extend] at J
        simpa [List.append_assoc,Nat.add_assoc] using J⟩
  let V:∀ n,State n:=Nat.rec start next
  let B (n:ℕ):Ω:=reply n (V n)
  have E (n:ℕ):(V n).val=(List.range n).map (fun i=>(A i,B i)):=by
    induction n with
    | zero=>simp [V,start]
    | succ n ih=>
      change (V n).val++[(A n,B n)]=(List.range (n+1)).map _
      rw [ih,List.range_succ,List.map_append]
      rfl
  have recurrent (n:ℕ):Recurs d (pairedProper (P++((List.range n).map (fun i=>(A i,B i)))) [])
      (P.length+n):=by
    have J:=(V n).property.2
    rw [E n] at J
    simpa using J
  have stableB (n:ℕ):StableOne d (pairedProper (P++(V n).val) [])
      (P++(V n).val).length (A n) (B n):=stable n (V n)
  have strict:StrictMono B:=strictMono_nat_of_lt_succ fun n=>by
    have J:=(answer_one_iff (paired_empty_length (P:=P++(V (n+1)).val))).mp
      (stableB (n+1)).1
    have mem:(A n,B n)∈P++(V (n+1)).val:=by
      rw [E (n+1)]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
    exact J.1 _ (show B n ∈ (P++(V (n+1)).val).map Prod.fst++[]++(P++(V (n+1)).val).map Prod.snd from List.mem_append_right _ (List.mem_map_of_mem mem))
  refine ⟨B,strict,recurrent,?_⟩
  intro n
  have sub:P.Sublist (P++(V n).val):=List.sublist_append_left _ _
  have H:P.head?=(P++(V n).val).head?:=by
    obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp head
    simp [e]
  exact stable_paired_project sub wide H (stableB n)

#print axioms stable_paired_project
#print axioms cofinal_above_limit
#print axioms right_head_bound
#print axioms coherent_stable_ladder
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
