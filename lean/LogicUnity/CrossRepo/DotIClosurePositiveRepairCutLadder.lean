import LogicUnity.CrossRepo.DotIClosurePositiveRepairLimitMarkers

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

/-- Actual cut-limit application of the least-wide escape reduction.
TWO higher cuts are chosen, so the limiting reply is strictly
below the fixed test roof, not an invalid proper point at
the roof itself. The parent and every coherent finite extension
hold at that very roof; the limiting child is false there.
The parent request still has an actual answer at that roof
whose full child holds, but not the selected ladder limit. -/
theorem cut_limit_wide_escape_counterexample
    (C:CutLimit d) (small:(Set.Iio d).Countable)
    (H:∃ W l p x,3≤l∧SingleEscape d p W l x) :
    ∃ (P:List (Ω×Ω)) (h v:Ω×Ω) (x q r y:Ω) (A B:ℕ→Ω),
      3≤P.length∧P.head?=some h∧P.getLast?=some v∧
      x<q∧Cut q∧y≤q∧q<r∧r<d∧
      StrictMono A∧StrictMono B∧(∀ n,v.1<A n∧A n<x)∧
      (∀ t<x,∃ n,t<A n)∧(∀ n,B n<y)∧(∀ t<y,∃ n,t<B n)∧
      (∀ n,Recurs d (pairedProper (P++((List.range n).map (fun i=>(A i,B i)))) []) (P.length+n))∧
      (∀ n,Fact (pairedProper (P++((List.range n).map (fun i=>(A i,B i)))) []++[r]) (P.length+n))∧
      LadderRefl h.1 r P A B∧
      Answer (BelowR Fact r) (pairedProper P []++[r]) P.length [x] [y]∧
      ¬Fact (pairedProper (P++[(x,y)]) []++[r]) (P.length+1)∧
      (∃ z,Answer (BelowR Fact r) (pairedProper P []++[r]) P.length [x] [z]∧
       Fact (pairedProper (P++[(x,z)]) []++[r]) (P.length+1)∧z≠y)∧
      Reach h.1 y∧(¬PosCoreI h.1→y<reachBound reg h.1) := by
  classical
  obtain ⟨W,l,p,x,wide,E,min,lim⟩:=least_wide_escape_limit reg H
  have len:W.length=2*l:=by simpa using E.suitable.1
  obtain ⟨P,plen,eq⟩:=paired_representation len
  have pw:3≤P.length:=by omega
  have ne:P≠[]:=by intro e;simp [e] at pw
  let h:=P.head ne
  let v:=P.getLast ne
  have hd:P.head?=some h:=List.head?_eq_some_head ne
  have last:P.getLast?=some v:=List.getLast?_eq_some_getLast ne
  have Rp:Recurs d (pairedProper P []) P.length:=by simpa [eq,plen] using E.often
  have Req:ReqAt (pairedProper P []++[d]) P.length [x]:=by simpa [eq,plen] using E.asks
  have no:∀ y,¬StableOne d (pairedProper P []) P.length x y:=by simpa [eq,plen] using E.no
  obtain ⟨L,R,xd⟩:=paired_req_iff.mp Req
  have pp:h.1=p:=Option.some.inj ((paired_head (M:=[]) hd).symm.trans (eq.symm ▸ E.head))
  let F:=insert x (pairedProper P []).toFinset
  have Fd:∀ z∈F,z<d:=by
    intro z hz
    rcases Finset.mem_insert.mp hz with e|e
    · exact e ▸ xd
    obtain ⟨s,sd,T⟩:=Rp.first
    have hm:z∈pairedProper P []:=List.mem_toFinset.mp e
    have hf:z∈pairedProper P []++[s]:=List.mem_append_left _ hm
    exact (before_last T _ hm).trans sd
  obtain ⟨q,qd,Fq,Cq⟩:=C F Fd
  have xq:x<q:=Fq _ (by simp [F])
  have hq:h.1<q:=Fq _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_of_head? (paired_head (M:=[]) hd))))
  have xs:(Set.Iio x).Countable:=small.mono (Set.Iio_subset_Iio xd.le)
  obtain ⟨A,B,y,ma,mb,Al,Ac,Bl,Bc,yq,pr,st,ans,N,Rch,RB⟩:=
    least_escape_ladder_residual reg pw h v hd last hq Cq qd Rp Req no min lim xs
  obtain ⟨q',q'd,qQ,CQ⟩:=C {q} (by simp [qd])
  have qq':q<q':=qQ _ (by simp)
  obtain ⟨r,qr,rd,T,NT⟩:=ladder_fixed_roof reg CQ q'd h hd (hq.trans qq') pw pr N
  have yr:y<r:=(yq.trans_lt qq').trans_le qr
  have Ar:Answer (BelowR Fact r) (pairedProper P []++[r]) P.length [x] [y]:=by
    have J:=(answer_one_iff (paired_empty_length (P:=P))).mp ans
    exact (answer_one_iff (paired_empty_length (P:=P))).mpr ⟨J.1,yr,J.2.2⟩
  have parent:Fact (pairedProper P []++[r]) P.length:=by simpa using T 0
  have req':ReqAt (pairedProper P []++[r]) P.length [x]:=paired_req_iff.mpr
    ⟨L,R,xq.trans (qq'.trans_le qr)⟩
  obtain ⟨z,A',B'⟩:=fact_steps r _ _ parent ⟨by simp [paired_empty_length],by omega⟩ x req'
  rw [paired_extend] at B'
  refine ⟨P,h,v,x,q,r,y,A,B,pw,hd,last,xq,Cq,yq,qq'.trans_le qr,rd,ma,mb,Al,Ac,Bl,Bc,pr,T,
    ladder_reflects h hd mb T,Ar,NT,⟨z,A',B',?_⟩,Rch,RB⟩
  intro e
  exact NT (e ▸ B')

#print axioms cut_limit_wide_escape_counterexample
end LogicUnity.CrossRepo.DotIClosurePositiveRepair