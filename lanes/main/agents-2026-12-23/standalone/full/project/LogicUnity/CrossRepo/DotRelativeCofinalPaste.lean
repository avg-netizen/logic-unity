-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeCofinalPaste; 53 of 64 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightRelativeLaws

/-! # DotRelativeCofinalPaste

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeCofinalPaste:
`paste_cofinal_cover`.
-/

namespace LogicUnity.CrossRepo.DotRelativeCofinalPaste

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le Cover Cof)

open RnCarlson2016Part1Sec2 DotWilkenHeight

/-- Only left parameters with a row-two link need be carried by the
cofinal map. Row-one links over all other parameters follow by limit
closure before the move and interpolation after the move. -/
theorem paste_cofinal_cover {ρ a b : O} (p : 0<ρ) (A : Order.IsSuccLimit a)
    (ab : rel1 ρ a b) {X Y : Finset O} (CX : IsRhoClosed ρ (↑X:Set O))
    (CY : IsRhoClosed ρ (↑Y:Set O)) (xa : ∀ x∈X,x<a) (xy : ∀ x∈X,∀ y∈Y,x<y)
    (C : Cof ρ (rel1 ρ) (rel2 ρ) X Y a)
    {h : O→O} (H : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) h)
    (hy : ∀ y∈Y,a≤h y ∧ h y≤b)
    (row2 : ∀ x∈X,∀ y∈Y,rel2 ρ x y → rel2 ρ x (h y)) :
    ∃ f : O→O, Cover ρ (rel1 ρ) (rel2 ρ) X Y f ∧ ∀ y∈Y,f y=h y := by
  let f (z : O) := if z∈X then z else h z
  have fx (z : O) (zm : z∈X) : f z=z := if_pos zm
  have fy (z : O) (zm : z∈Y) : f z=h z :=
    if_neg (fun zx=>(lt_irrefl _) (xy z zx z zm))
  have xm (x : O) (xx : x∈X) (y : O) (yy : y∈Y) : x<f y :=
    (xa x xx).trans_le ((hy y yy).1.trans_eq (fy y yy).symm)
  have mono : StrictMonoOn f (↑(X∪Y):Set O) := by
    intro x hx y hy xy'
    rcases Finset.mem_union.1 hx with hx|hx <;> rcases Finset.mem_union.1 hy with hy|hy
    · rwa [fx _ hx,fx _ hy]
    · rw [fx _ hx]; exact xm x hx y hy
    · exact (xy'.not_gt (xy y hy x hx)).elim
    · rw [fy _ hx,fy _ hy]; exact H.2.1.1 hx hy xy'
  have cl : IsRhoClosed ρ (↑(X∪Y):Set O) := by
    rw [Finset.coe_union]; exact lemma_2_2_4_union CX CY
  have emb : IsRhoEmb ρ (↑(X∪Y):Set O) f := by
    refine lemma_2_4_3_imp_1 p cl mono (lemma_2_4_2_imp_3 p cl ?_)
    intro z r d rp m
    rcases Finset.mem_union.1 m with m|m
    · have s := (lemma_2_2_3 p).1 CX _ _ d rp m
      rw [fx _ m,fx _ s]; exact ⟨rfl,d⟩
    · have s := (lemma_2_2_3 p).1 CY _ _ d rp m
      rw [fy _ m,fy _ s]
      exact (lemma_2_4_1_imp_2 p CY H.2.1) _ _ d rp m
  refine ⟨f,⟨⟨cl,emb,?_⟩,fx⟩,fy⟩
  intro x hx y yy
  rcases Finset.mem_union.1 hx with hx|hx <;> rcases Finset.mem_union.1 yy with yy|yy
  · rw [fx _ hx,fx _ yy]; exact ⟨id,id⟩
  · rw [fx _ hx,fy _ yy]
    refine ⟨fun r=>?_,row2 _ hx _ yy⟩
    have ra : rel1 ρ x a := by
      apply relative_first_limit A (xa x hx)
      intro z xz za
      obtain ⟨g,G,gb⟩ := C z za
      have P := (G.1.2.2 x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ yy)).1 r
      rw [G.2 x hx] at P
      exact relative_first_between xz (gb y yy).1.le P
    exact relative_first_between ((xa x hx).le.trans (hy y yy).1) (hy y yy).2
      (relative_first_trans p ra ab)
  · exact ⟨fun r=>((xy y yy x hx).not_ge (rel1_le r)).elim,
      fun r=>((xy y yy x hx).not_ge (rel2_le r)).elim⟩
  · rw [fy _ hx,fy _ yy]; exact H.2.2 _ hx _ yy

end LogicUnity.CrossRepo.DotRelativeCofinalPaste
