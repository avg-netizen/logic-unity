
import LogicUnity.CrossRepo.DotIClosureSignedSpliceFinitePull

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureShiftNative
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {b c q : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ}

/-- One fixed failed native test. Genuine image reflections exist
eventually, but every such reflection eventually uses an output
outside the image of any prescribed finite pool below the source
roof. This is an actual ultra-limit escape, not a fixed-depth test. -/
def EvOutputEscape (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  ∃ F : Finset Ω,(∀ z∈F,z<q) ∧
    (¬∃ h,Test (BelowR Fact q) W l F h) ∧
    (∀ᶠ f in U.toFilter,∃ h,
      Test (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) l
        (F.image (spliceAt c id f)) h) ∧
    ∀ H : Finset Ω,(∀ z∈H,z<q) →
      ∀ᶠ f in U.toFilter,∀ h,
        Test (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) l
          (F.image (spliceAt c id f)) h →
        ∃ z∈F,h (spliceAt c id f z)∉H.image (spliceAt c id f)

theorem ev_output_escape (u : BlockSplit reg b c U)
    (v : SignedLimit b (stageOneI reg) U) (E : EvExact c q U)
    (row : ∀ z∈W,z<q) (N : ¬Refl (BelowR Fact q) W q l)
    (J : ∀ᶠ f in U.toFilter,
      Refl (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) (spliceAt c id f q) l) :
    EvOutputEscape c q U W l := by
  classical
  change ¬∀ F : Finset Ω,(∀ z∈F,z<q) → ∃ h,Test (BelowR Fact q) W l F h at N
  push Not at N
  obtain ⟨F,lo,N⟩:=N
  have mono := splice_mono_event reg u v (insert q F)
  refine ⟨F,lo,fun ⟨h,T⟩=>N h T,?_ ,?_⟩
  · refine (J.and mono).mono ?_
    intro f ⟨R,M⟩
    apply R
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact M _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self _ _) (lo _ hx)
  intro H low
  let G := F∪H∪W.toFinset
  have sF : F⊆G := Finset.subset_union_left.trans Finset.subset_union_left
  have sH : H⊆G := Finset.subset_union_right.trans Finset.subset_union_left
  have sW (z) (hz : z∈W) : z∈G := Finset.mem_union_right _ (List.mem_toFinset.mpr hz)
  have LG (z) (hz : z∈G) : z<q := by
    rcases Finset.mem_union.mp hz with h|h
    · exact (Finset.mem_union.mp h).elim (lo _) (low _)
    exact row _ (List.mem_toFinset.mp h)
  refine ((E.copy_event reg u v LG).and (splice_mono_event reg u v (insert q G))).mono ?_
  intro f ⟨C,M⟩ h T
  by_contra! Q
  have top (z) (hz : z∈G) : spliceAt c id f z<spliceAt c id f q :=
    M _ (Finset.mem_insert_of_mem hz) _ (Finset.mem_insert_self _ _) (LG _ hz)
  obtain ⟨k,V⟩:=pull_test_finite C LG top sF sW T
    (fun z hz=>Finset.image_subset_image sH (Q z hz))
  exact N k V

def EvBasicEscape (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  EvOutputEscape c q U W l ∨ (l=3 ∧ W.length=5 ∧ EvOutputEscape c q U (W.drop 3) 1)

/-- On the Basic branch of a source-negative/native-image-positive
trace, the missing test is genuine and cannot be a shape defect.
The additional pointer reflection is included. -/
theorem ev_basic_escape (u : BlockSplit reg b c U)
    (v : SignedLimit b (stageOneI reg) U) (E : EvExact c q U)
    (N : ¬Basic (BelowR Fact q) q (W++[q]) l)
    (J : ∀ᶠ f in U.toFilter, Fact (W.map (spliceAt c id f)++[spliceAt c id f q]) l) :
    EvBasicEscape c q U W l := by
  classical
  obtain ⟨f,T,M⟩:=(J.and (splice_mono_event reg u v (W++[q]).toFinset)).exists
  have sh : ShapedFacts.Shape (W++[q]) l :=
    (shape_map_iff_of_strictMonoOn M (fun x hx=>List.mem_toFinset.mpr hx) (l:=l)).mpr
      (by simpa only [List.map_append,List.map_singleton] using fact_shape T)
  have row (x) (hx : x∈W) : x<q :=
    (List.pairwise_append.mp sh.1).2.2 _ hx _ (by simp)
  by_cases R : Refl (BelowR Fact q) W q l
  · right
    have n : ¬ (∀ e : l=3, (W++[q]).length=6 →
      ShapedFacts.Shape ((W++[q]).drop 3) 1 ∧
        Refl (BelowR Fact q) ((W++[q]).drop 3).dropLast q 1) :=
      fun A=>N ⟨sh,by simpa only [List.dropLast_concat] using R,A⟩
    push Not at n
    obtain ⟨hl,sz,n⟩:=n
    have len : W.length=5 := by simp at sz;omega
    have D : (W++[q]).drop 3=W.drop 3++[q] := by
      rw [List.drop_append_of_le_length (by omega)]
    have pshape : ShapedFacts.Shape ((W++[q]).drop 3) 1 := by
      refine ⟨sh.1.sublist (List.drop_sublist ..),by decide,?_⟩
      simp [sz]
    have no : ¬Refl (BelowR Fact q) (W.drop 3) q 1 := by
      intro A
      exact n pshape (by simpa only [D,List.dropLast_concat] using A)
    have Je : ∀ᶠ f in U.toFilter,
      Refl (BelowR Fact (spliceAt c id f q)) ((W.drop 3).map (spliceAt c id f))
        (spliceAt c id f q) 1 := J.mono fun f T=>by
      have B := (fact_unfold (c:=spliceAt c id f q) (by simp) T).1.2.2 hl (by simp [len])
      have D' : (W.map (spliceAt c id f)++[spliceAt c id f q]).drop 3=
          (W.drop 3).map (spliceAt c id f)++[spliceAt c id f q] := by
        rw [←List.map_singleton,←List.map_append,←List.map_drop,D,List.map_append,List.map_singleton]
      simpa only [D',List.dropLast_concat] using B.2
    exact ⟨hl,len,ev_output_escape reg u v E (fun _ hz=>row _ (List.mem_of_mem_drop hz)) no Je⟩
  exact .inl (ev_output_escape reg u v E row R
    (J.mono fun f T=>by simpa only [List.dropLast_concat] using (fact_unfold (c:=spliceAt c id f q) (by simp) T).1.2.1))

#print axioms ev_output_escape
#print axioms ev_basic_escape
end LogicUnity.CrossRepo.DotIClosureSignedSplice
