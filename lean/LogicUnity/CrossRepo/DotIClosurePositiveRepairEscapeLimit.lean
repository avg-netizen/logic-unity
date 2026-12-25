import LogicUnity.CrossRepo.DotIClosurePositiveRepairOmegaGap
import LogicUnity.CrossRepo.DotIClosurePositiveRepairAdjacent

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

theorem recurrent_matched_projection (S:Q.Sublist P) (L:3≤Q.length)
    (H:Q.head?=P.head?) (E:Q.getLast?=P.getLast?)
    (R:Recurs d (pairedProper P []) P.length) :
    Recurs d (pairedProper Q []) Q.length := by
  intro F low
  obtain ⟨y,yd,K,T⟩:=R F low
  exact ⟨y,yd,K,full_matched_projection S L H E T⟩

/-- Stable requests at a cofinal limit are successors-closed
in arbitrary suitable width >=3. A stable earlier request
has a recurring child. Complete its immediate next left
request; the reply is the immediate successor of the old
reply. Remove the older pair by full matched projection. -/
theorem stable_paired_succ (wide:3≤P.length)
    (R:StableOne d (pairedProper P []) P.length x y)
    (Req:ReqAt (pairedProper P []++[d]) P.length [stepUp reg x]) :
    StableOne d (pairedProper P []) P.length (stepUp reg x) (stepUp reg y) := by
  let Q:=P++[(x,y)]
  have qlen:Q.length=P.length+1:=by simp [Q]
  have qwide:2≤Q.length:=by omega
  have qne:Q≠[]:=by simp [Q]
  have RQ:Recurs d (pairedProper Q []) Q.length:=by
    rw [qlen]
    have K:=R.2
    rw [paired_extend] at K
    exact K
  obtain ⟨L,H,D⟩:=paired_req_iff.mp Req
  have pn:P≠[]:=by intro E;simp [E] at wide
  have yx:stepUp reg x<y:=by
    let v:=P.head pn
    have V:v∈P:=List.head_mem pn
    have A:=(answer_one_iff (paired_empty_length (P:=P))).mp R.1
    exact (H _ V).trans (A.1 _ (by simp [pairedProper,List.mem_map_of_mem V]))
  have ReqQ:ReqAt (pairedProper Q []++[d]) Q.length [stepUp reg x]:=paired_req_iff.mpr
    ⟨fun v hv=>by
        rcases List.mem_append.mp hv with e|e
        · exact L _ e
        · obtain rfl:=List.mem_singleton.mp e
          exact (cov_step reg x).1,
      fun v hv=>by
        rcases List.mem_append.mp hv with e|e
        · exact H _ e
        · obtain rfl:=List.mem_singleton.mp e
          exact yx,D⟩
  obtain ⟨A,C⟩:=recurrent_adjacent_step reg qne qwide (x,y) (by simp [Q]) RQ ReqQ
  have QP:P.Sublist Q:=List.sublist_append_left _ _
  have hd:P.head?=Q.head?:=by
    cases P with
    | nil=>simp at wide
    | cons v tl=>simp [Q]
  have E:=(answer_one_iff (paired_empty_length (P:=Q))).mp A
  have even:Fact (pairedProper P [stepUp reg x]++[stepUp reg y]) (P.length+1):=
    even_matched_projection QP wide hd (by rw [←paired_intermediate];exact E.2.2)
  refine ⟨(answer_one_iff (paired_empty_length (P:=P))).mpr
    ⟨fun z hz=>E.1 _ ((paired_sublist (M:=[]) QP).subset hz),E.2.1,by
      rw [paired_intermediate];exact even⟩,?_⟩
  rw [paired_extend]
  have sub:(P++[(stepUp reg x,stepUp reg y)]).Sublist (Q++[(stepUp reg x,stepUp reg y)]):=
    QP.append (List.Sublist.refl _)
  have hd':(P++[(stepUp reg x,stepUp reg y)]).head?=(Q++[(stepUp reg x,stepUp reg y)]).head?:=by
    cases P with
    | nil=>simp at wide
    | cons v tl=>simp [Q]
  exact (by
    simpa using recurrent_matched_projection sub (by simp;omega) hd' (by simp) (by simpa using C))

theorem stable_request_succ (len:W.length=2*l) (wide:3≤l)
    (R:StableOne d W l x y) (Req:ReqAt (W++[d]) l [stepUp reg x]) :
    StableOne d W l (stepUp reg x) (stepUp reg y) := by
  obtain ⟨P,plen,E⟩:=paired_representation len
  rw [←E,←plen] at R Req ⊢
  exact stable_paired_succ reg (by omega) R Req

include reg in
/-- The globally least unstable request among rows of stride
>=3 is a genuine LIMIT point. This is not just far from
the original last left point: no immediate predecessor
of the request can be unstable in any such recurring row,
and successor closure then excludes a successor minimum. -/
theorem least_wide_escape_limit
    (H:∃ W l p x,3≤l∧SingleEscape d p W l x) :
    ∃ W l p x,3≤l∧SingleEscape d p W l x∧
      (∀ y<x,∀ V n a,3≤n→¬SingleEscape d a V n y) ∧
      (∀ z,¬z⋖x) := by
  classical
  let A:={x:Ω|∃ W l p,3≤l∧SingleEscape d p W l x}
  have ne:A.Nonempty:=by obtain ⟨W,l,p,x,L,R⟩:=H;exact ⟨x,W,l,p,L,R⟩
  let x:=wellFounded_lt.min A ne
  obtain ⟨W,l,p,L,E⟩:=show x∈A from wellFounded_lt.min_mem A ne
  have min:∀ y<x,∀ V n a,3≤n→¬SingleEscape d a V n y:=
    fun y yx V n a L R=>wellFounded_lt.not_lt_min A ⟨V,n,a,L,R⟩ yx
  refine ⟨W,l,p,x,L,E,min,?_⟩
  intro z zx
  have len:W.length=2*l:=by simpa using E.suitable.1
  obtain ⟨P,plen,eq⟩:=paired_representation len
  have pn:P≠[]:=by intro zz;simp [zz] at plen;omega
  let v:=P.getLast pn
  have V:v∈P:=List.getLast_mem pn
  have R:ReqAt (pairedProper P []++[d]) P.length [x]:=by simpa [eq,plen] using E.asks
  obtain ⟨A,B,C⟩:=paired_req_iff.mp R
  have vz:v.1≤z:=zx.le_of_lt (A _ V)
  rcases vz.eq_or_lt with e|vz
  · -- The request itself is immediate after the last left.
    have xx:stepUp reg v.1=x:=
      (le_of_not_gt ((cov_step reg v.1).2 (e ▸ zx.1))).antisymm
        (le_of_not_gt (fun K=>zx.2 (e.symm ▸ (cov_step reg v.1).1) K))
    have Rec:Recurs d (pairedProper P []) P.length :=by simpa [eq,plen] using E.often
    have R':ReqAt (pairedProper P []++[d]) P.length [stepUp reg v.1]:=xx.symm ▸ R
    obtain ⟨A',B'⟩:=recurrent_adjacent_step reg pn (by omega) v (List.getLast?_eq_some_getLast pn) Rec R'
    rw [←paired_extend,eq,plen,xx] at B'
    rw [eq,plen,xx] at A'
    exact E.no _ ⟨A',B'⟩
  have pw:(pairedProper P []).Pairwise (·<·):=by
    exact (List.pairwise_append.mp (show (pairedProper P []++[d]).Pairwise (·<·) by rw [eq];exact E.often.shape.1)).1
  have Rz:ReqAt (pairedProper P []++[d]) P.length [z]:=paired_req_iff.mpr
    ⟨fun u hu=>(paired_last_left_bound pn pw u hu).trans_lt vz,
      fun u hu=>zx.1.trans (B _ hu),zx.1.trans C⟩
  have Rz':ReqAt (W++[d]) l [z]:=by simpa [eq,plen] using Rz
  obtain ⟨y,Stable⟩:∃ y,StableOne d W l z y:=by
    by_contra! bad
    exact min z zx.1 W l p L ⟨E.head,E.often,E.suitable,Rz',bad⟩
  have eq':stepUp reg z=x:=
    (le_of_not_gt ((cov_step reg z).2 zx.1)).antisymm
      (le_of_not_gt (zx.2 (cov_step reg z).1))
  have stab:=stable_request_succ reg len L Stable (eq'.symm ▸ E.asks)
  rw [eq'] at stab
  exact E.no _ stab

#print axioms recurrent_matched_projection
#print axioms stable_paired_succ
#print axioms stable_request_succ
#print axioms least_wide_escape_limit
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
