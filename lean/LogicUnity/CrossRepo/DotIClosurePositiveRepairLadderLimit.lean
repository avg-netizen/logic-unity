import LogicUnity.CrossRepo.DotIClosurePositiveRepairLadder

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

/-- Forward reach is closed at an increasing cofinal chain
of actual reached points. All finite tests fit in one member. -/
theorem reach_cofinal_targets {B:ℕ→Ω} (py:p≤y) (low:∀ n,B n<y)
    (cof:∀ z<y,∃ n,z<B n) (R:∀ n,Reach p (B n)) : Reach p y := by
  classical
  refine ⟨py,?_⟩
  intro F FL
  by_cases ne:F.Nonempty
  · obtain ⟨n,Bn⟩:=cof _ (FL _ (F.max'_mem ne))
    exact (R n).2 F (fun z hz=>(F.le_max' _ hz).trans_lt Bn)
  · exact (R 0).2 F (fun z hz=>(ne ⟨z,hz⟩).elim)

/-- Exact paired-limit residual of a least wide escaping
request. In a cut-limit regime (or with one chosen higher
cut), there is a SINGLE increasing coherent ladder of
smaller stable requests and replies. Its reply limit is
strictly below d, is a native lower Answer to the original
least request, but its completed row does not recur. Every
finite prefixRec of the ladder, not just each diagonal pair,
recurs at d. For a noncore head the entire reply limit is
strictly inside the original native reach component. -/
theorem least_escape_ladder_residual
    (wide:3≤P.length) (h v:Ω×Ω) (head:P.head?=some h)
    (last:P.getLast?=some v) (hq:h.1<q) (Q:Cut q) (qd:q<d)
    (R:Recurs d (pairedProper P []) P.length)
    (Req:ReqAt (pairedProper P []++[d]) P.length [x])
    (no:∀ y,¬StableOne d (pairedProper P []) P.length x y)
    (min:∀ z<x,∀ W l p,3≤l→¬SingleEscape d p W l z)
    (lim:∀ z,¬z⋖x) (small:(Set.Iio x).Countable) :
    ∃ A B:ℕ→Ω,∃ y:Ω,
      StrictMono A∧StrictMono B∧(∀ n,v.1<A n∧A n<x)∧
      (∀ t<x,∃ n,t<A n)∧
      (∀ n,B n<y)∧(∀ t<y,∃ n,t<B n)∧y≤q∧
      (∀ n,Recurs d (pairedProper (P++((List.range n).map (fun i=>(A i,B i)))) []) (P.length+n))∧
      (∀ n,StableOne d (pairedProper P []) P.length (A n) (B n))∧
      Answer (BelowR Fact d) (pairedProper P []++[d]) P.length [x] [y]∧
      ¬Recurs d (pairedProper (P++[(x,y)]) []) (P.length+1)∧
      Reach h.1 y∧(¬PosCoreI h.1→y<reachBound reg h.1) := by
  classical
  have V:v∈P:=List.mem_of_getLast? last
  obtain ⟨L,RR,xd⟩:=paired_req_iff.mp Req
  obtain ⟨A,mono,low,cof⟩:=cofinal_above_limit small lim (L _ V)
  have pne:P≠[]:=by intro E;simp [E] at wide
  have eq:v=P.getLast pne:=Option.some.inj (last.symm.trans (List.getLast?_eq_some_getLast pne))
  have pw:(pairedProper P []).Pairwise (·<·):=(List.pairwise_append.mp R.shape.1).1
  have Areq:∀ n,ReqAt (pairedProper P []++[d]) P.length [A n]:=by
    intro n
    exact paired_req_iff.mpr ⟨fun z hz=>(paired_last_left_bound pne pw z hz).trans_lt
      (eq ▸ (low n).1),fun z hz=>(low n).2.trans (RR _ hz),(low n).2.trans xd⟩
  obtain ⟨B,strict,prefixRec,stable⟩:=coherent_stable_ladder wide R h head Req min mono
    (fun n=>(low n).2) Areq
  have Bq:∀ n,B n<q:=by
    intro n
    have S:=(stable n).2
    obtain ⟨z,zd,T⟩:=S.first
    rw [paired_extend] at T
    let P':=P++[(A n,B n)]
    have hd':P'.head?=some h:=by
      obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp head
      simp [P',E]
    have H: (pairedProper P' []++[z]).head?=some h.1:=by
      obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp (paired_head (M:=[]) hd')
      rw [E];simp
    have M:B n∈(pairedProper P' []++[z]).dropLast:=by
      rw [List.dropLast_concat]
      exact List.mem_append_right _ (List.mem_map_of_mem (show (A n,B n)∈P' by simp [P']))
    have T':Fact (pairedProper P' []++[z]) (P.length+1):=T
    exact Q T' (by simp [paired_empty_length,P'];omega)
      ⟨h.1,List.mem_of_head? H,hq⟩ _ M
  let Vset:={y:Ω | ∀ n,B n<y}
  have ne:Vset.Nonempty:=⟨q,Bq⟩
  let y:=wellFounded_lt.min Vset ne
  have by':∀ n,B n<y:=wellFounded_lt.min_mem Vset ne
  have yq:y≤q:=wellFounded_lt.min_le (s:=Vset) Bq
  have ycof:∀ t<y,∃ n,t<B n:=by
    intro t ty
    by_contra! K
    exact ty.not_ge (wellFounded_lt.min_le (s:=Vset)
      (show t∈Vset from fun n=>(strict (Nat.lt_succ_self n)).trans_le (K (n+1))))
  have Yd:y<d:=yq.trans_lt qd
  have Yans:=limit_reply_from_cofinal_answers (by omega : 2≤P.length) Req Yd by' ycof
    (fun n=>(stable n).1)
  have Yno:¬Recurs d (pairedProper (P++[(x,y)]) []) (P.length+1):=by
    intro E
    apply no y
    exact ⟨Yans,by rwa [paired_extend]⟩
  have reachB (n:ℕ):Reach h.1 (B n):=by
    obtain ⟨z,_,T⟩:=(stable n).2.first
    rw [paired_extend] at T
    let P':=P++[(A n,B n)]
    have hd':P'.head?=some h:=by
      obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp head
      simp [P',E]
    have H:(pairedProper P' []++[z]).head?=some h.1:=by
      obtain ⟨tl,E⟩:=List.head?_eq_some_iff.mp (paired_head (M:=[]) hd')
      rw [E];simp
    have M:B n∈(pairedProper P' []++[z]).dropLast:=by
      rw [List.dropLast_concat]
      exact List.mem_append_right _ (List.mem_map_of_mem (show (A n,B n)∈P' by simp [P']))
    exact fact_head_reach T (by simp [paired_empty_length,P'];omega) H M
  have reachY:Reach h.1 y:=reach_cofinal_targets ((show h.1≤B 0 from (reachB 0).1).trans (by' 0).le) by' ycof reachB
  exact ⟨A,B,y,mono,strict,low,cof,by',ycof,yq,prefixRec,stable,Yans,Yno,reachY,
    fun N=>((global_reach_iff reg N).mp reachY).2⟩

#print axioms reach_cofinal_targets
#print axioms least_escape_ladder_residual
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
