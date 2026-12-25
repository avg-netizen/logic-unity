import LogicUnity.CrossRepo.DotIClosurePositiveRepairTailRefl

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
variable {p q r a b x y z d c:Ω}
variable {l n:ℕ} {W:List Ω}

/-- Upward lift along a local Reach needs no global Safety:
all source continuations already have proper labels below
their own source roof. This permits descent through the
greatest LOCAL tail cut below an arbitrary target roof and
then lift within its locally reached interval. -/
theorem fact_lift_local (rp:Reach r p) (T:Fact (W++[r]) l) :
    Fact (W++[p]) l := by
  let Family:List Ω→ℕ→Prop:=fun V n=>Fact (V++[r]) n
  refine single_coinduct (P:=Family) ?_ ?_ T
  · intro V n H s x Req
    have size:V.length=2*n:=by simpa using s.1
    have Rr:=req_change size (by have :=s.2;omega) (before_last H) Req
    obtain ⟨y,A,B⟩:=fact_steps r _ _ H ⟨by simpa [Suitable] using s.1,s.2⟩ x Rr
    obtain ⟨L,M,E⟩:=(answer_one_iff size).mp A
    exact ⟨y,(answer_one_iff size).mpr ⟨L,M.trans_le rp.1,E⟩,B⟩
  · intro V n H
    exact Local.basic (fact_unfold (by simp) H).1 (before_last H)
      rp.1 le_rfl rp.2 (Local.of_le rp.1)

/-- Basic descent via the tail restoration lemma, including
the special pointer of the stride-three even row. -/
theorem tail_basic_at_local_cut (ab:a⋖b) (old:OldSafe b)
    (C:TailCut b r z) (rz:r<z)
    (low:∀ t∈W,b≤t∧t<r) (T:Fact (W++[z]) l)
    (ih:∀ q<z,TailDescends b q) :
    Basic (BelowR Fact r) r (W++[r]) l := by
  by_cases short:W.length≤l
  · have B:Fact (W++[r]) l:=(fact_iff_shape_of_len_lt (by simp;omega)).mpr
      (shape_smaller (fact_shape T) (fun _ ht=>(low _ ht).2))
    exact (fact_unfold (by simp) B).1
  have pw:W.Pairwise (·<·):=(List.pairwise_append.mp (fact_shape T).1).1
  have lpos:0<l:=(fact_shape T).2.1
  have B:=(fact_unfold (c:=z) (by simp) T).1
  refine ⟨shape_smaller B.1 (fun _ ht=>(low _ ht).2),?_,?_⟩
  · rw [List.dropLast_concat]
    apply tail_restore_refl ab old C rz low pw lpos (lt_of_not_ge short) _ ih
    simpa using B.2.1
  intro e L
  have len:W.length=5:=by simp at L;omega
  have K:=B.2.2 e (by simp [len])
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat] at K
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat]
  refine ⟨shape_smaller K.1 (fun t ht=>(low _ (List.mem_of_mem_drop ht)).2),?_⟩
  have P:(W.drop 3).Pairwise (·<·):=pw.sublist (List.drop_sublist _ _)
  exact tail_restore_refl ab old C rz (fun t ht=>low _ (List.mem_of_mem_drop ht)) P
    (by decide) (by simp [len]) K.2 ih

/-- Main conditional global descent: when old heads satisfy
OldSafe, every LOCAL tail cut has the same descending
terminal law as a true global Cut. The cutoff can depend on
the outer reflection roof. This removes the old global-cut
hypothesis for all higher tail-head facts and ALL completion
widths, even across nonsingleton relative components. -/
theorem tail_descends_all (ab:a⋖b) (old:OldSafe b) : ∀ z,TailDescends b z := by
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih=>
    intro c r Z W l zZ C bc cr rz low T
    rcases rz.eq_or_lt with rfl|rz
    · exact T
    obtain ⟨k,K⟩:=tail_base_exists (bc.trans cr) rz
    have ck:c≤k:=K.greatest _ (C.mono_roof zZ.le) cr
    have kz:k<z:=K.le.trans_lt rz
    let Family:List Ω→ℕ→Prop:=fun V n=>
      Fact (V++[z]) n∧(∀ t∈V,b≤t∧t<c)
    have rootFact:Fact (W++[k]) l:=by
      refine single_coinduct (P:=Family) ?_ ?_ ⟨T,low⟩
      · intro V n H s x Req
        have size:V.length=2*n:=by simpa using s.1
        have Rq:=req_change size (by have :=s.2;omega) (before_last H.1) Req
        obtain ⟨y,A,B⟩:=fact_steps z _ _ H.1 ⟨by simpa [Suitable] using s.1,s.2⟩ x Rq
        have ne:V≠[]:=by intro e;simp [e] at size;have :=s.2;omega
        let p:=V.head ne
        have hd:V.head?=some p:=List.head?_eq_some_head ne
        have hd':(extendPair V n x y).head?=some p:=expand_head (by have :=s.2;omega) hd
        have fullHead:(extendPair V n x y++[z]).head?=some p:=by
          obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd'
          rw [e];simp
        have ord:=H.2 _ (List.head_mem ne)
        have L:n+1+2≤(extendPair V n x y++[z]).length:=by
          have J:=extendPair_len (a:=x) (b:=y) size
          simp;have :=s.2;omega
        have lower:∀ t∈extendPair V n x y,b≤t∧t<c:=by
          intro t ht
          have Bc:=C B L (fun t ht=>by
            rcases List.mem_append.mp ht with e|e
            · exact (before_last B _ e).trans zZ
            exact (List.mem_singleton.mp e).symm ▸ zZ) fullHead ord.1 ord.2
            t (by rwa [List.dropLast_concat])
          have hMem:t∈extendPair V n x y++[z]:=List.mem_append_left _ ht
          have hp:p≤t:=by
            obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp fullHead
            have pw:=(fact_shape B).1
            rw [e] at pw hMem
            rcases List.mem_cons.mp hMem with e|e
            · exact e.ge
            exact ((List.pairwise_cons.mp pw).1 _ e).le
          exact ⟨ord.1.trans hp,Bc⟩
        have yk:y<k:=(lower _ (by simp [extendPair,expand])).2.trans_le ck
        obtain ⟨R,S,E⟩:=(answer_one_iff size).mp A
        exact ⟨y,(answer_one_iff size).mpr ⟨R,yk,E⟩,B,lower⟩
      · intro V n H
        exact tail_basic_at_local_cut ab old K.cut kz
          (fun t ht=>⟨(H.2 _ ht).1,(H.2 _ ht).2.trans_le ck⟩) H.1 ih
    exact fact_lift_local K.reach rootFact

include reg in
/-- Actual relative-root version: if all positive-core heads
in the relevant tail are absent, relative roots really are
tail cuts for every roof, not only local. This yields the
same downward terminal law across them, despite old sparse
core crossings. -/
theorem relative_root_tail_descends (ab:a⋖b) (old:OldSafe b)
    (R:RelativeRoot c) (noCore:∀ p,b≤p→p<c→¬PosCoreI p)
    (cr:c≤r) (rz:r≤z)
    (low:∀ t∈W,b≤t∧t<c) (T:Fact (W++[z]) l) :
    Fact (W++[r]) l := by
  have bc:b≤c:=by
    by_contra! H
    have ne:W≠[]:=by have :=(fact_shape T).2.1;have :=(fact_shape T).2.2;intro e;simp [e] at *;omega
    obtain ⟨v,vm⟩:=List.exists_mem_of_ne_nil W ne
    exact (H.trans_le (low _ vm).1).not_gt (low _ vm).2
  have C:TailCut b c (stepUp reg z):=by
    intro V n p T len lo hd bp pc t ht
    by_contra! ct
    exact R.2 _ pc (noCore _ bp pc) ((fact_head_reach T len hd ht).trim pc.le ct)
  exact tail_descends_all ab old z (c:=c) (r:=r) (cap:=stepUp reg z)
    (cov_step reg z).1 C bc cr rz low T

#print axioms fact_lift_local
#print axioms tail_basic_at_local_cut
#print axioms tail_descends_all
#print axioms relative_root_tail_descends
end LogicUnity.CrossRepo.DotIClosurePositiveRepair