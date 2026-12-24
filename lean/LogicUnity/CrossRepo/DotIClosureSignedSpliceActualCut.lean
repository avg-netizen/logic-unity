
import LogicUnity.CrossRepo.DotIClosureSignedSpliceGapAnswer
import LogicUnity.CrossRepo.DotIClosureSignedSpliceOutputGap

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureShiftNative DotIClosureLinked
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c q : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ} {F : Finset Ω}

inductive EvCutPath (c q : Ω) (U : Ultrafilter (Ω→Ω)) : List Ω→ℕ→Prop
  | output {W : List Ω} {l : ℕ}
      (E : OutputGap c q U W l) : EvCutPath c q U W l
  | pointer {W : List Ω}
      (len : W.length=5) (E : OutputGap c q U (W.drop 3) 1) : EvCutPath c q U W 3
  | reply {W : List Ω} {l : ℕ} {u0 t : Ω} {w : (Ω→Ω)→Ω}
      (E : EvReplyEscape c q U W l u0)
      (G : GapCut c q t U w) (row : ∀ z∈W,z<t)
      (T : ∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (w f) f)
      (limit : t<c→t<q→
        Answer (BelowR Fact q) (W++[q]) l [u0] [t] ∧
        BadOne q (extendPair W l u0 t) (l+1) ∧
        ∀ᶠ f in U.toFilter,¬ImageOneReply c q W l u0 t f) :
      EvCutPath c q U W l
  | later {W : List Ω} {l : ℕ} {u0 v0 : Ω}
      (s : Suitable (W++[q]) l) (R : ReqAt (W++[q]) l [u0])
      (A : Answer (BelowR Fact q) (W++[q]) l [u0] [v0])
      (J : ∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (spliceAt c id f v0) f)
      (next : EvCutPath c q U (extendPair W l u0 v0) (l+1)) :
      EvCutPath c q U W l

/-- Full native negative induction retaining the source BadOne
witness. The actual terminal escape has a well-ordered source cut,
and if a reply-cut is strictly in the reset prefix it supplies a
genuine lower Answer whose source child remains BadOne and whose
image completion is eventually absent. -/
theorem eventual_gain_cut_path (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (N : ¬Fact (W++[q]) l)
    (T : ∀ᶠ f in U.toFilter,Fact (W.map (spliceAt c id f)++[spliceAt c id f q]) l) :
    EvCutPath c q U W l := by
  classical
  have Bad := BadOne.complete N
  clear N
  induction Bad with
  | @basic W l no =>
    obtain ⟨f,T0,M⟩:=(T.and (splice_mono_event reg u v (W++[q]).toFinset)).exists
    have sh : ShapedFacts.Shape (W++[q]) l :=
      (shape_map_iff_of_strictMonoOn M (fun x hx=>List.mem_toFinset.mpr hx) (l:=l)).mpr
        (by simpa only [List.map_append,List.map_singleton] using fact_shape T0)
    have row (x) (hx : x∈W) : x<q :=
      (List.pairwise_append.mp sh.1).2.2 _ hx _ (by simp)
    rcases ev_basic_escape reg u v E no T with A|⟨hl,len,A⟩
    · have J : ∀ᶠ f in U.toFilter,
          Refl (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f))
            (spliceAt c id f q) l :=
        T.mono fun f Q=>by simpa only [List.dropLast_concat] using
          (fact_unfold (c:=spliceAt c id f q) (by simp) Q).1.2.1
      exact .output (output_gap reg u v row A J)
    · subst l
      have D : (W++[q]).drop 3=W.drop 3++[q] := by
        rw [List.drop_append_of_le_length (by omega)]
      have J : ∀ᶠ f in U.toFilter,
          Refl (BelowR Fact (spliceAt c id f q)) ((W.drop 3).map (spliceAt c id f))
            (spliceAt c id f q) 1 := T.mono fun f Q=>by
        have B := (fact_unfold (c:=spliceAt c id f q) (by simp) Q).1.2.2 rfl (by simp [len])
        have D' : (W.map (spliceAt c id f)++[spliceAt c id f q]).drop 3=
            (W.drop 3).map (spliceAt c id f)++[spliceAt c id f q] := by
          rw [←List.map_singleton,←List.map_append,←List.map_drop,D,List.map_append,List.map_singleton]
        simpa only [D',List.dropLast_concat] using B.2
      exact .pointer len (output_gap reg u v (fun _ hz=>row _ (List.mem_of_mem_drop hz)) A J)
  | @ask W l u0 s R no ih =>
    by_cases good : ∃ w<q,∀ᶠ f in U.toFilter,ImageOneReply c q W l u0 (spliceAt c id f w) f
    · obtain ⟨w,wq,J⟩:=good
      have A := fixed_reply_pull reg u v E s R wq J
      have next : ∀ᶠ f in U.toFilter,
          Fact ((extendPair W l u0 w).map (spliceAt c id f)++[spliceAt c id f q]) (l+1) :=
        J.mono fun f Q=>by rw [extendPair_map];exact Q.2
      exact .later s R A J (ih _ A next)
    have Esc : EvReplyEscape c q U W l u0 := by
      refine ⟨s,R,image_reply_event reg u v s R T,?_⟩
      intro H low
      have K : ∀ᶠ f in U.toFilter,∀ w∈H,¬ImageOneReply c q W l u0 (spliceAt c id f w) f := by
        apply (eventually_all_finset H).mpr
        intro w hw
        exact (U.em (fun f=>ImageOneReply c q W l u0 (spliceAt c id f w) f)).resolve_left
          (fun J=>good ⟨w,low _ hw,J⟩)
      refine K.mono ?_
      intro f Q w T hw
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
      exact Q _ hz T
    obtain ⟨w,t,G,row,J⟩:=reply_gap reg u v Esc
    refine .reply Esc G row J (fun tc tq=>?_ )
    obtain ⟨A,N⟩:=fixed_gap_answer Esc G row J tc tq
    exact ⟨A,no _ A,N⟩

/-- The least eventual defect of a splice cannot occur below the
reset boundary: every label of a true row there is fixed. -/
theorem eventual_defect_ge (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (H : EvDefectAt c q U) : c≤q := by
  by_contra! qc
  obtain ⟨W,l,T⟩:=H
  obtain ⟨f,N,M⟩:=(T.and (splice_mono_event reg u v (W++[q]).toFinset)).exists
  have sh : ShapedFacts.Shape (W++[q]) l := by
    by_cases A : Fact (W++[q]) l
    · exact fact_shape A
    have B : Fact ((W++[q]).map (spliceAt c id f)) l :=
      Classical.byContradiction (fun Q=>N ⟨fun h=>(A h).elim,fun h=>(Q h).elim⟩)
    exact (shape_map_iff_of_strictMonoOn M (fun x hx=>List.mem_toFinset.mpr hx) (l:=l)).mpr (fact_shape B)
  have lo (z) (hz : z∈W++[q]) : z<c := by
    rcases List.mem_append.mp hz with h|h
    · exact ((List.pairwise_append.mp sh.1).2.2 _ h _ (by simp)).trans qc
    exact (List.mem_singleton.mp h).trans_lt qc
  have eq : (W++[q]).map (spliceAt c id f)=W++[q] :=
    (List.map_congr_left (g:=id) (fun z hz=>if_pos (lo _ hz))).trans (List.map_id _)
  exact N (eq.symm ▸ Iff.rfl)

/-- A first actual uniform changed row (from arbitrary denied
support) yields a least eventual native discrepancy. A gain has
the full cut-localized native trace; the loss is kept explicitly
as its own remaining branch. -/
theorem actual_least_cut_defect (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (N : DeniedStep reg a b F) :
    ∃ q,c≤q ∧ EvExact c q U ∧
      ((∃ W l,¬Fact (W++[q]) l ∧ EvCutPath c q U W l) ∨
       (∃ W l,Fact (W++[q]) l ∧
         ∀ᶠ f in U.toFilter,¬Fact (W.map (spliceAt c id f)++[spliceAt c id f q]) l)) := by
  obtain ⟨xs,l,r,C⟩:=u.uniform reg v N
  have ne : xs≠[] := by intro h; have n := r.len; simp [h] at n
  have H : ∃ q,EvDefectAt c q U := by
    refine ⟨xs.getLast ne,xs.dropLast,l,?_⟩
    rwa [List.dropLast_append_getLast ne]
  obtain ⟨q,Q,E⟩:=least_eventual_defect H
  have cq := eventual_defect_ge reg u v Q
  obtain ⟨W,l,J⟩:=Q
  refine ⟨q,cq,E,?_⟩
  by_cases T : Fact (W++[q]) l
  · exact .inr ⟨W,l,T,J.mono (fun f N V=>N ⟨fun _=>by simpa using V,fun _=>T⟩)⟩
  left
  have V : ∀ᶠ f in U.toFilter,Fact (W.map (spliceAt c id f)++[spliceAt c id f q]) l :=
    J.mono fun f C=>Classical.byContradiction (fun N=>C
      ⟨fun T'=>(T T').elim,fun Q=>(N (by simpa using Q)).elim⟩)
  exact ⟨W,l,T,eventual_gain_cut_path reg u v E T V⟩

#print axioms eventual_gain_cut_path
#print axioms eventual_defect_ge
#print axioms actual_least_cut_defect
end LogicUnity.CrossRepo.DotIClosureSignedSplice
