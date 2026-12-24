
import LogicUnity.CrossRepo.DotIClosureSignedSpliceGapCut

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
variable {b c q : Ω} {U : Ultrafilter (Ω→Ω)}
variable {W : List Ω} {l : ℕ}

/-- One actual failed test, one fixed input in it, and one genuine
eventual selector of entire bounded image reflections. The selected
escaped output has an ordinary source order cut. The whole native
test (all pins and all lower signed source data) is retained. -/
def OutputGap (c q : Ω) (U : Ultrafilter (Ω→Ω)) (W : List Ω) (l : ℕ) : Prop :=
  ∃ F : Finset Ω,∃ j∈F,∃ H : (Ω→Ω)→Ω→Ω,∃ t,
    (∀ z∈F,z<q) ∧ (¬∃ h,Test (BelowR Fact q) W l F h) ∧
    (∀ᶠ f in U.toFilter,
       Test (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) l
          (F.image (spliceAt c id f)) (H f) ∧
       ∀ z∈F,H f (spliceAt c id f z)<spliceAt c id f q) ∧
    GapCut c q t U (fun f=>H f (spliceAt c id f j))

theorem output_gap (u : BlockSplit reg b c U) (v : SignedLimit b S U)
    (row : ∀ z∈W,z<q) (E : EvOutputEscape c q U W l)
    (R : ∀ᶠ f in U.toFilter,
      Refl (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) (spliceAt c id f q) l) :
    OutputGap c q U W l := by
  classical
  obtain ⟨F,lo,N,_,escape⟩:=E
  let Good (f : Ω→Ω) (h : Ω→Ω) :=
    Test (BelowR Fact (spliceAt c id f q)) (W.map (spliceAt c id f)) l
      (F.image (spliceAt c id f)) h ∧ ∀ z∈F,h (spliceAt c id f z)<spliceAt c id f q
  let G := insert q (F∪W.toFinset)
  have iq : q∈G := Finset.mem_insert_self ..
  have iF (z) (hz : z∈F) : z∈G := Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
  have iW (z) (hz : z∈W) : z∈G := Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
  have A : ∀ᶠ f in U.toFilter,∃ h,Good f h := by
    refine (R.and (splice_mono_event reg u v G)).mono ?_
    intro f ⟨Q,M⟩
    have Z' : ∀ z∈W.map (spliceAt c id f),z<spliceAt c id f q := by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact M _ (iW _ hx) _ iq (row _ hx)
    have LF' : ∀ z∈F.image (spliceAt c id f),z<spliceAt c id f q := by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
      exact M _ (iF _ hx) _ iq (lo _ hx)
    obtain ⟨h,bd,mono,fix,pin,keep⟩:=bounded_refl Z' Q LF'
    refine ⟨h,⟨mono,fix,pin,?_⟩,fun z hz=>bd _ (Finset.mem_image_of_mem _ hz)⟩
    intro ys n T supp
    refine ⟨keep _ _ T.1 supp,?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
    exact bd _ (supp _ hy)
  let H (f : Ω→Ω) := if A : ∃ h,Good f h then A.choose else id
  have H' : ∀ᶠ f in U.toFilter,Good f (H f) :=
    A.mono fun f J=>by simp only [H,dif_pos J];exact J.choose_spec
  have fixed : ∃ j∈F,∀ z<q,∀ᶠ f in U.toFilter,H f (spliceAt c id f j)≠spliceAt c id f z := by
    by_contra! no
    have chooseZ (j : Ω) (hj : j∈F) :
        ∃ z<q,∀ᶠ f in U.toFilter,H f (spliceAt c id f j)=spliceAt c id f z := by
      obtain ⟨z,zq,K⟩:=no j hj
      exact ⟨z,zq,K⟩
    let Z (j : Ω) := if h : j∈F then (chooseZ j h).choose else q
    have zq (j : Ω) (hj : j∈F) : Z j<q := by
      simp only [Z,dif_pos hj]
      exact (chooseZ j hj).choose_spec.1
    have eq (j : Ω) (hj : j∈F) : ∀ᶠ f in U.toFilter,
        H f (spliceAt c id f j)=spliceAt c id f (Z j) := by
      simp only [Z,dif_pos hj]
      exact (chooseZ j hj).choose_spec.2
    let H0 := F.image Z
    have low (z : Ω) (hz : z∈H0) : z<q := by
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hz
      exact zq _ hj
    obtain ⟨f,⟨J,K⟩,L⟩:=((H'.and ((eventually_all_finset F).mpr eq)).and
      (escape H0 low)).exists
    obtain ⟨j,hj,miss⟩:=L _ J.1
    exact miss ((K _ hj).symm ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj))
  obtain ⟨j,jF,K⟩:=fixed
  obtain ⟨t,V⟩:=gap_cut reg u v (w:=fun f=>H f (spliceAt c id f j))
    (H'.mono fun _ h=>h.2 _ jF) K
  exact ⟨F,j,jF,H,t,lo,N,H',V⟩

#print axioms output_gap
end LogicUnity.CrossRepo.DotIClosureSignedSplice
