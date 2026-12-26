-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPairUp; 117 of 277 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightRelativeLaws
import LogicUnity.CrossRepo.DotWilkenHeightRelativeRebase

/-! # DotRelativeFirstPairUp

7 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPairUp:
`EmptyLocalCopies`, `internal_copies`, `second_interpolates_first`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPairUp

open Ordinal

open Classical

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_spec rel2_spec rel2_le_rel1 Cover Cof Up)

open DotWilkenHeight

open RnCarlson2016Part1Sec2

/-- A stand-alone form of Carlson I §6's cofinal small-copy input. -/
def EmptyLocalCopies (ρ d : O) : Prop :=
  ∀ Y : Finset O, (∀ y∈Y,y<d) → IsRhoClosed ρ (↑Y:Set O) → Cof ρ (rel1 ρ) (rel2 ρ) ∅ Y d

private theorem image_eq (Y : Finset O) (f : O→O) :
    (↑(Y.image f):Set O)=f '' (↑Y:Set O) := by
  classical
  ext z
  exact Finset.mem_image

private theorem image_sub (Y : Finset O) (f : O→O) :
    f '' (↑Y:Set O) ⊆ (↑(Y.image f):Set O) :=
  (image_eq Y f).symm.subset

private theorem restrictRight {ρ : O} {X Y : Finset O}
    (cy : IsRhoClosed ρ (↑Y:Set O)) {g : O→O}
    (gC : Cover ρ (rel1 ρ) (rel2 ρ) X Y g) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) g :=
  covering_of_subset_closed cy (fun _ m=>Finset.mem_union_right _ m) gC.1

private theorem imageClosed {ρ : O} (p : 0<ρ) {Y : Finset O} {g : O→O}
    (gC : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) g) :
    IsRhoClosed ρ (↑(Y.image g):Set O) := by
  rw [image_eq]
  exact lemma_2_9_3 p gC

/-- Pull a cofinally represented finite right-hand diagram below the first
block width and then place it cofinally there. Fixed left-hand parameters
can be restored after the pure right-hand transport. -/
theorem internal_copies {ρ d S : O} (p : 0<ρ) (d0 : 0<d) (dS : d<S)
    (reach : rel1 ρ d S) (locals : EmptyLocalCopies ρ d)
    {X Y : Finset O} (cy : IsRhoClosed ρ (↑Y:Set O))
    (C : Cof ρ (rel1 ρ) (rel2 ρ) X Y S) (t : O) (td : t<d) :
    ∃ G : O→O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) G ∧
      ∀ y∈Y, t<G y ∧ G y<d := by
  classical
  obtain ⟨g,gC,gB⟩ := C d dS
  let V := Y.image g
  have G := restrictRight cy gC
  have cv : IsRhoClosed ρ (↑V:Set O) := imageClosed p G
  have vB : ∀ v∈V,d≤v ∧ v<S := by
    intro v vm
    obtain ⟨y,ym,rfl⟩ := Finset.mem_image.1 vm
    exact ⟨(gB y ym).1.le,(gB y ym).2⟩
  have nilCl : IsRhoClosed ρ (↑((∅ : Finset O)∪V):Set O) := by simpa using cv
  obtain ⟨h,hC,_,hB,_⟩ := (rel1_spec.1 reach).2 ∅ V (by simp) vB nilCl
  let W := V.image h
  have H := restrictRight cv hC
  have cw : IsRhoClosed ρ (↑W:Set O) := imageClosed p H
  have wB : ∀ w∈W,w<d := by
    intro w wm
    obtain ⟨v,vm,rfl⟩ := Finset.mem_image.1 wm
    exact hB v vm
  obtain ⟨k,kC,kB⟩ := locals W wB cw t td
  have K := restrictRight cw kC
  have GH := lemma_2_9_1 G (image_sub Y g) H
  have incl : (h∘g) '' (↑Y:Set O) ⊆ (↑W:Set O) := by
    rintro _ ⟨y,ym,rfl⟩
    exact Finset.mem_image_of_mem h (Finset.mem_image_of_mem g ym)
  refine ⟨k∘(h∘g),lemma_2_9_1 GH incl K,?_⟩
  intro y ym
  exact kB _ (Finset.mem_image_of_mem h (Finset.mem_image_of_mem g ym))

/-- Carlson I 3.7(2) on the full covering-defined relative rows.
The cofinal images at the larger bound are pulled back over both the
original left parameters and a fresh finite threshold pin. -/
theorem second_interpolates_first {ρ a b c : O} (p : 0<ρ) (ab : a≤b)
    (bc : rel1 ρ b c) (ac : rel2 ρ a c) : rel2 ρ a b := by
  classical
  rcases (rel1_le bc).lt_or_eq with lt|rfl
  · obtain ⟨_,up,down⟩ := rel2_spec.1 ac
    refine rel2_spec.2 ⟨ab,?_,?_⟩
    · intro X Y hx hy cx cy xy co u ub
      obtain ⟨g,gC,gB⟩ := up X Y hx hy cx cy xy co b lt
      let V := Y.image g
      have G := restrictRight cy gC
      have cv : IsRhoClosed ρ (↑V:Set O) := imageClosed p G
      have vB : ∀ v∈V,b≤v ∧ v<c := by
        intro v vm
        obtain ⟨y,ym,rfl⟩ := Finset.mem_image.1 vm
        exact ⟨(gB y ym).1.le,(gB y ym).2⟩
      let U : Finset O := {u,fOp ρ 0 u}
      have cu : IsRhoClosed ρ (↑U:Set O) := by
        apply (lemma_2_2_3_f0 p).2
        intro z zm
        change z∈U at zm
        change fOp ρ 0 z∈U
        rcases (show z=u ∨ z=fOp ρ 0 u by simpa [U] using zm) with rfl|rfl
        · simp [U]
        · have D : ρ∣fOp ρ 0 u := ⟨u/ρ,fOp_zero ρ u⟩
          simp [U, (fOp_zero_eq_self_iff_dvd p).2 D]
      let Z := X∪U
      have zb : ∀ z∈Z,z<b := by
        intro z zm
        rcases Finset.mem_union.mp zm with xx|uu
        · exact (hx z xx).trans_le ab
        · rcases (show z=u ∨ z=fOp ρ 0 u by simpa [U] using uu) with rfl|rfl
          · exact ub
          · exact (fOp_zero_le ρ u).trans_lt ub
      have unionClosed {P Q : Finset O} (cp : IsRhoClosed ρ (↑P:Set O))
          (cq : IsRhoClosed ρ (↑Q:Set O)) : IsRhoClosed ρ (↑(P∪Q):Set O) := by
        rw [Finset.coe_union]
        exact lemma_2_2_4_union cp cq
      have cl := unionClosed (unionClosed cx cu) cv
      obtain ⟨h,hC,between,below,_⟩ := (rel1_spec.1 bc).2 Z V zb vB cl
      have incl : g '' (↑(X∪Y):Set O) ⊆ (↑(Z∪V):Set O) := by
        rintro _ ⟨x,m,rfl⟩
        rcases Finset.mem_union.mp m with m|m
        · rw [gC.2 _ m]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ m)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem g m)
      refine ⟨h∘g,⟨lemma_2_9_1 gC.1 incl hC.1,?_⟩,?_⟩
      · intro x xm
        change h (g x)=x
        rw [gC.2 _ xm,hC.2 x (Finset.mem_union_left _ xm)]
      · intro y ym
        have vm : g y∈V := Finset.mem_image_of_mem g ym
        exact ⟨between u (Finset.mem_union_right _ (by simp [U])) _ vm,below _ vm⟩
    · intro X Y hx hy cl
      obtain ⟨g,gC,xy',gB,side⟩ := down X Y hx
        (fun y m=>⟨(hy y m).1,(hy y m).2.trans lt⟩) cl
      exact ⟨g,gC,xy',gB,fun y m yb=>side y m (relative_first_trans p yb bc)⟩
  · exact ac

end LogicUnity.CrossRepo.DotRelativeFirstPairUp
