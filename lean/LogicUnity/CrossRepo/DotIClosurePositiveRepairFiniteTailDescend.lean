import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteTailRestore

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
variable {l n:ℕ} {W:List Ω} {F G H:Finset Ω} {f:Ω→Ω}

/-- Restore ALL upper inputs in a reflection at a LOCAL tail
cut. The last proper coordinate, used as an additional fixed
test, is mapped to a strict predecessor by the actual shift
pin. Thus every cut retreat stays beyond all original pins.
The older terminal descent needed to preserve restored FACTS
is at strictly smaller source roofs. -/
theorem tail_restore_refl_finite (ab:a⋖b) (old:OldFinite reg b)
    (C:TailCut b r z) (rz:r<z)
    (low:∀ t∈W,b≤t∧t<r)
    (pw:W.Pairwise (·<·)) (pos:0<l) (len:l<W.length)
    (R:Refl (BelowR Fact z) W z l)
    (ih:∀ q<z,TailDescends b q) :
    Refl (BelowR Fact r) W r l := by
  classical
  intro F FL
  obtain ⟨E,subFE,EL,guards⟩:=finite_guard_hull reg (b:=b) FL
  obtain ⟨G,sub,gLow,track⟩:=tail_track_finset (b:=b) (fun t ht=>(EL _ ht).trans rz)
  have ne:W≠[]:=by intro e;simp [e] at len
  let v:=W.getLast ne
  let H:=insert a (insert v G)
  have va:b≤v:=(low _ (List.getLast_mem ne)).1
  have vr:v<r:=(low _ (List.getLast_mem ne)).2
  have HL:∀ t∈H,t<z:=by
    intro t ht
    simp only [H,Finset.mem_insert] at ht
    rcases ht with e|e|e
    · exact e ▸ (ab.1.trans_le va).trans vr |>.trans rz
    · exact e ▸ vr.trans rz
    exact gLow _ e
  have gs:G⊆H:=(Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have es:=sub.trans gs
  have fs:=subFE.trans es
  have aH:a∈H:=by simp [H]
  have vH:v∈H:=by simp [H]
  obtain ⟨g,gb,M,fix,pin,keep⟩:=bounded_refl
    (fun t ht=>(low _ ht).2.trans rz) R HL
  have Q:PosCopy b H g:=
    ⟨M,fun t ht tb=>fix _ ht (fun k hk=>tb.trans_le (low _ hk).1),
      fun _ _ sub T=>keep _ _ T sub⟩
  have ga:g a=a:=Q.2.1 _ aH ab.1
  have high (t) (ht:t∈H) (bt:b≤t):b≤g t:=le_of_not_gt
    (fun L=>ab.2 (ga.symm.trans_lt (M _ aH _ ht (ab.1.trans_le bt))) L)
  have gv:g v<v:=by
    let i:=W.length-1-l
    have iv:i+l=W.length-1:=by dsimp [i];omega
    have vi:i+l<W.length:=by omega
    have il:i<W.length:=by omega
    have e:W[i+l]'vi=v:=by
      dsimp [v]
      rw [List.getLast_eq_getElem ne]
      simp only [iv]
    have Y:W[i+l]?=some v:=by rw [List.getElem?_eq_getElem vi,e]
    have X:W[i]?=some W[i]:=List.getElem?_eq_getElem il
    have eq:g v=W[i]:=pin i _ _ X Y vH
    exact eq.trans_lt (e ▸ (List.pairwise_iff_getElem.mp pw i (i+l) _ _ (by omega)))
  have tracksG:=track g (posCopy_mono_subset Q gs) (fun t ht=>gb _ (gs ht))
    (fun t ht=>high _ (gs ht))
  have tracks:TailTracks b z E H g:=by
    intro t ht bt
    obtain ⟨a,ag,A,L⟩:=tracksG _ ht bt
    exact ⟨a,gs ag,A,L⟩
  obtain ⟨c,vc,cr,K,small,upper⟩:=tracks.pull Q es vH va gv vr C
    (fun t ht L=>((EL _ ht).not_ge L).elim)
  let h:Ω→Ω:=fun t=>if t<c then g t else t
  have bc:b≤c:=va.trans vc.le
  have Q':PosCopy b F h:=tail_preserve_high_finite reg old K bc (posCopy_mono_subset Q es) subFE guards
    (fun t ht=>(FL _ ht).trans rz) (fun t ht=>gb _ (es ht)) small upper (fun t ht=>high _ (es ht))
    (fun y hy cy V n vl T=>ih (g y) (gb _ (fs hy)) (gb _ (fs hy)) K bc cy (upper _ (subFE hy) cy) vl T)
  have hsmall (t) (ht:t∈F):h t<r:=by
    by_cases tc:t<c
    · exact (if_pos tc).trans_lt ((small _ (subFE ht) tc).trans_le cr)
    exact (if_neg tc).trans_lt (FL _ ht)
  have maxW:∀ t∈W,t≤v:=by
    intro t ht
    obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp ht
    dsimp [v]
    rw [List.getLast_eq_getElem ne]
    exact low_of_at pw _ (by omega) le_rfl
  refine ⟨h,Q'.1,?_,?_,?_⟩
  · intro t ht L
    have tc:t<c:=(L _ (List.getLast_mem ne)).trans vc
    exact (if_pos tc).trans (fix _ (fs ht) L)
  · intro j x y X Y hy
    have yc:y<c:=(maxW _ (List.mem_of_getElem? Y)).trans_lt vc
    exact (if_pos yc).trans (pin _ _ _ X Y (fs hy))
  · intro V m T onF
    refine ⟨Q'.2.2 _ _ onF T.1,?_⟩
    intro t ht
    obtain ⟨s,sm,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? ht)
    exact hsmall _ (onF _ sm)

/-- Basic descent via the tail restoration lemma, including
the special pointer of the stride-three even row. -/
theorem tail_basic_at_local_cut_finite (ab:a⋖b) (old:OldFinite reg b)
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
    apply tail_restore_refl_finite reg ab old C rz low pw lpos (lt_of_not_ge short) _ ih
    simpa using B.2.1
  intro e L
  have len:W.length=5:=by simp at L;omega
  have K:=B.2.2 e (by simp [len])
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat] at K
  rw [List.drop_append_of_le_length (by omega),List.dropLast_concat]
  refine ⟨shape_smaller K.1 (fun t ht=>(low _ (List.mem_of_mem_drop ht)).2),?_⟩
  have P:(W.drop 3).Pairwise (·<·):=pw.sublist (List.drop_sublist _ _)
  exact tail_restore_refl_finite reg ab old C rz (fun t ht=>low _ (List.mem_of_mem_drop ht)) P
    (by decide) (by simp [len]) K.2 ih

/-- Main conditional global descent: when old heads satisfy
OldSafe, every LOCAL tail cut has the same descending
terminal law as a true global Cut. The cutoff can depend on
the outer reflection roof. This removes the old global-cut
hypothesis for all higher tail-head facts and ALL completion
widths, even across nonsingleton relative components. -/
theorem tail_descends_all_finite (ab:a⋖b) (old:OldFinite reg b) : ∀ z,TailDescends b z := by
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
        exact tail_basic_at_local_cut_finite reg ab old K.cut kz
          (fun t ht=>⟨(H.2 _ ht).1,(H.2 _ ht).2.trans_le ck⟩) H.1 ih
    exact fact_lift_local K.reach rootFact

include reg in
/-- Actual relative-root version: if all positive-core heads
in the relevant tail are absent, relative roots really are
tail cuts for every roof, not only local. This yields the
same downward terminal law across them, despite old sparse
core crossings. -/
theorem relative_root_tail_descends_finite (ab:a⋖b) (old:OldFinite reg b)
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
  exact tail_descends_all_finite reg ab old z (c:=c) (r:=r) (cap:=stepUp reg z)
    (cov_step reg z).1 C bc cr rz low T

#print axioms tail_restore_refl_finite
#print axioms tail_basic_at_local_cut_finite
#print axioms tail_descends_all_finite
#print axioms relative_root_tail_descends_finite
end LogicUnity.CrossRepo.DotIClosurePositiveRepair
