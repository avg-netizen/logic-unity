
import LogicUnity.CrossRepo.DotIClosureSignedSpliceInputPool
import LogicUnity.CrossRepo.DotIClosureSignedSpliceFinitePush

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureShiftNative
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {a b c q : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ}

def InputGap (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  ∃ A : (Ω→Ω)→Finset Ω,∃ w : (Ω→Ω)→Ω,∃ t,
    GapCut c q t U w ∧
    ∀ᶠ f in U.toFilter,w f∈A f ∧ (∀ z∈A f,z<spliceAt c id f q) ∧
      ¬∃ h,Test (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) l (A f) h

/-- In a genuine source-positive/image-negative reflection, all
fixed source pools are answered eventually. Choose actual failed
image tests and then one escaped input among them, even if their
sizes vary without bound. Countability is of the source roof,
already available by the full-support hull collapse. -/
theorem ev_input_gap (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (aq : a<q) (small : (Set.Iio q).Countable)
    (row : ∀ z∈W,z<q) (R : Refl (BelowR Fact q) W q l)
    (N : ∀ᶠ f in U.toFilter,
      ¬Refl (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) (spliceAt c id f q) l) :
    InputGap c q U W l := by
  classical
  let Bad (f : Ω→Ω) (F : Finset Ω) :=
    (∀ z∈F,z<spliceAt c id f q) ∧ ¬∃ h,Test
      (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) l F h
  have M : ∀ᶠ f in U.toFilter,∃ F,Bad f F := N.mono fun f h=>by
    change ¬∀ F : Finset Ω,(∀ z∈F,z<spliceAt c id f q) →
      ∃ h,Test (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) l F h at h
    push Not at h
    obtain ⟨F,L,N⟩:=h
    exact ⟨F,L,fun ⟨g,T⟩=>N g T⟩
  let A (f : Ω→Ω) := if E : ∃ F,Bad f F then E.choose else ∅
  have A' : ∀ᶠ f in U.toFilter,Bad f (A f) :=
    M.mono fun f J=>by simp only [A,dif_pos J];exact J.choose_spec
  have esc (H : Finset Ω) (low : ∀ z∈H,z<q) :
      ∀ᶠ f in U.toFilter,∃ z∈A f,z∉H.image (spliceAt c id f) := by
    refine (A'.and (source_test_event reg u v E row R low)).mono ?_
    intro f ⟨⟨low,N⟩,h,T⟩
    by_contra! Q
    exact N ⟨h,⟨fun _ x _ y=>T.1 _ (Q _ x) _ (Q _ y),
      fun _ x=>T.2.1 _ (Q _ x),
      fun i x y ex ey hz=>T.2.2.1 _ _ _ ex ey (Q _ hz),
      fun ys n old supp=>T.2.2.2 _ _ old (fun _ j=>Q _ (supp _ j))⟩⟩
  obtain ⟨w,t,G,W⟩:=input_pool_gap reg u v aq small (A'.mono fun _ j=>j.1) esc
  exact ⟨A,w,t,G,(W.and A').mono fun _ h=>⟨h.1,h.2.1,h.2.2⟩⟩

def BasicInputGap (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  InputGap c q U W l ∨ (l=3 ∧ W.length=5 ∧ InputGap c q U (W.drop 3) 1)

/-- The native Basic loss is never simply a shape loss under the
actual splice; it is a genuine missing input at one of the two
reflection clauses. -/
theorem ev_basic_input_gap (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (E : EvExact c q U) (aq : a<q) (small : (Set.Iio q).Countable)
    (T : Fact (W++[q]) l)
    (N : ∀ᶠ f in U.toFilter,
      ¬Basic (BelowR Fact (spliceAt c id f q)) (spliceAt c id f q)
        (W.map (spliceAt c id f)++[spliceAt c id f q]) l) :
    BasicInputGap c q U W l := by
  classical
  have row := before_last T
  have B := (fact_unfold (c:=q) (by simp) T).1
  have R : Refl (BelowR Fact q) W q l := by simpa only [List.dropLast_concat] using B.2.1
  have Shape : ∀ᶠ f in U.toFilter,ShapedFacts.Shape (W.map (spliceAt c id f)++[spliceAt c id f q]) l :=
    (splice_mono_event reg u v (W++[q]).toFinset).mono fun f M=>by
      simpa only [List.map_append,List.map_singleton] using
        (shape_map_iff_of_strictMonoOn M (fun x hx=>List.mem_toFinset.mpr hx) (l:=l)).mp B.1
  rcases U.em (fun f=>Refl (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f))
    (spliceAt c id f q) l) with J|J
  · right
    obtain ⟨f,n,sh,r⟩:=(N.and (Shape.and J)).exists
    have hl : l=3 := Classical.byContradiction fun H=>n ⟨sh,by simpa only [List.dropLast_concat] using r,
      fun e _=>(H e).elim⟩
    have len : W.length=5 := Classical.byContradiction fun H=>n ⟨sh,by simpa only [List.dropLast_concat] using r,
      fun _ sz=>(H (by simp at sz;omega)).elim⟩
    have D : (W++[q]).drop 3=W.drop 3++[q] := by
      rw [List.drop_append_of_le_length (by omega)]
    have R' : Refl (BelowR Fact q) (W.drop 3) q 1 := by
      simpa only [D,List.dropLast_concat] using (B.2.2 hl (by simp [len])).2
    have M : ∀ᶠ f in U.toFilter,¬Refl (BelowR Fact (spliceAt c id f q))
      ((W.drop 3).map (spliceAt c id f)) (spliceAt c id f q) 1 := by
      refine (N.and (Shape.and J)).mono ?_
      intro f ⟨N,sh,J⟩ Q
      apply N
      refine ⟨sh,by simpa only [List.dropLast_concat] using J,?_⟩
      intro _ sz
      have D' : (W.map (spliceAt c id f)++[spliceAt c id f q]).drop 3=
          (W.drop 3).map (spliceAt c id f)++[spliceAt c id f q] := by
        rw [←List.map_singleton,←List.map_append,←List.map_drop,D,List.map_append,List.map_singleton]
      refine ⟨⟨sh.1.sublist (List.drop_sublist ..),by decide,by simp [sz]⟩,?_⟩
      simpa only [D',List.dropLast_concat] using Q
    exact ⟨hl,len,ev_input_gap reg u v E aq small (fun _ hz=>row _ (List.mem_of_mem_drop hz)) R' M⟩
  exact .inl (ev_input_gap reg u v E aq small row R J)

#print axioms ev_input_gap
#print axioms ev_basic_input_gap
end LogicUnity.CrossRepo.DotIClosureSignedSplice
