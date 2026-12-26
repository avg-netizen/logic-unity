-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativeLaws; 127 of 150 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallFirst

/-! # DotWilkenHeightRelativeLaws

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`relative_first_between`, `relative_first_trans`, `relative_first_limit`, `relative_second_trans`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O BinaryRow Pull Up Cof Cover rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel1_refl rel2_le_rel1 proper_rel1_dvd)

open RnCarlson2016Part1Sec2

private theorem partition_at (F : Finset O) (a : O) :
    F.filter (· < a) ∪ F.filter (a ≤ ·) = F := by
  classical
  ext z
  simp only [Finset.mem_union,Finset.mem_filter]
  exact ⟨fun h=>h.elim And.left And.left,fun h=>(lt_or_ge z a).imp (And.intro h) (And.intro h)⟩

private theorem cover_pull_finite {ρ a b : O} {r s : BinaryRow}
    {q : O→O→Prop} (P : Pull ρ r s a b q)
    {F : Finset O} (cl : IsRhoClosed ρ (↑F : Set O))
    (lt : ∀ x∈F,x<b) :
    ∃ f : O→O, IsRhoCovering ρ r s (↑F : Set O) f ∧
      (∀ z∈F,z<a → f z=z) ∧ (∀ z∈F,f z<a) ∧
      ∀ z∈F,a≤z → q z (f z) := by
  classical
  let X := F.filter (· < a)
  let Y := F.filter (a ≤ ·)
  have e : X∪Y=F := partition_at F a
  obtain ⟨f,Fc,_,bd,side⟩ := P X Y (fun z hz=>(Finset.mem_filter.mp hz).2)
    (fun z hz=>⟨(Finset.mem_filter.mp hz).2,lt z (Finset.mem_filter.mp hz).1⟩) (e.symm ▸ cl)
  refine ⟨f,e ▸ Fc.1,fun z hz za=>Fc.2 _ (Finset.mem_filter.mpr ⟨hz,za⟩),?_,?_⟩
  · intro z hz
    by_cases za : z<a
    · rwa [Fc.2 _ (Finset.mem_filter.mpr ⟨hz,za⟩)]
    · exact bd z (Finset.mem_filter.mpr ⟨hz,not_lt.mp za⟩)
  · exact fun z hz az=>side z (Finset.mem_filter.mpr ⟨hz,az⟩)

theorem relative_pull_compose {ρ a b c : O} {r s : BinaryRow}
    {q₁ q₂ q₃ : O→O→Prop} (p : 0<ρ) (ab : a<b) (bc : b≤c) (ad : ρ∣a)
    (A : Pull ρ r s a b q₁) (B : Pull ρ r s b c q₂)
    (combine : ∀ y z t, a≤y → y<c → a≤z → z<b →
      (y<b → z=y) → (b≤y → q₂ y z) → q₁ z t → q₃ y t) :
    Pull ρ r s a c q₃ := by
  classical
  intro X Y xa yb cc
  let F := insert a (X∪Y)
  have Fsub : X∪Y⊆F := fun _ h=>Finset.mem_insert_of_mem h
  have A0 : IsRhoClosed ρ (↑({a}:Finset O):Set O) := by
    apply (lemma_2_2_3_f0 p).2
    intro x hx
    have e : x=a := Finset.mem_singleton.mp hx
    subst x
    rwa [(fOp_zero_eq_self_iff_dvd p).2 ad]
  have Fc : IsRhoClosed ρ (↑F : Set O) := by
    have e : (↑F : Set O) = (↑({a}:Finset O):Set O) ∪ (↑(X∪Y):Set O) := by
      ext z
      change z∈insert a (X∪Y) ↔ z∈({a}:Finset O) ∨ z∈X∪Y
      simp only [Finset.mem_insert,Finset.mem_singleton]
    rw [e]
    exact lemma_2_2_4_union A0 cc
  have fb (x : O) (hx : x∈F) : x<c := by
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact ab.trans_le bc
    · exact (Finset.mem_union.mp h).elim (fun hx=>(xa _ hx).trans (ab.trans_le bc)) (fun hy=>(yb _ hy).2)
  obtain ⟨g,G,gx,gb,gside⟩ := cover_pull_finite B Fc fb
  let E := F.image g
  have im : ↑E = g '' (↑F : Set O) := by
    ext z
    exact Finset.mem_image
  have ec : IsRhoClosed ρ (↑E : Set O) := im.symm ▸ lemma_2_9_3 p G
  have eb (z : O) (hz : z∈E) : z<b := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact gb x hx
  obtain ⟨f,H,hx,hb,hs⟩ := cover_pull_finite A ec eb
  let j := f ∘ g
  have incl : ∀ x∈X∪Y, g x∈E := fun x hx=>Finset.mem_image_of_mem _ (Fsub hx)
  have J : IsRhoCovering ρ r s (↑(X∪Y):Set O) j := by
    apply lemma_2_9_1 (f:=g) (g:=f) (Y:=(↑E:Set O))
    · exact ⟨cc,⟨G.2.1.1.mono (fun _ hx=>Fsub hx),
      fun x hx y hy=>G.2.1.2 x (Fsub hx) y (Fsub hy)⟩,
      fun x hx y hy=>G.2.2 x (Fsub hx) y (Fsub hy)⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact incl x hx
    · exact H
  have fix (x : O) (h : x∈X) : j x=x := by
    have xm : x∈X∪Y := Finset.mem_union_left _ h
    have e := gx x (Fsub xm) ((xa x h).trans ab)
    show f (g x)=x
    exact (hx (g x) (incl x xm) (e.symm ▸ xa x h)).trans e
  refine ⟨j,⟨J,fix⟩,?_,fun y hy=>hb (g y) (incl y (Finset.mem_union_right _ hy)),?_⟩
  · intro x xx y yy
    rw [←fix x xx]
    exact J.2.1.1 (Finset.mem_union_left _ xx) (Finset.mem_union_right _ yy) ((xa x xx).trans_le (yb y yy).1)
  · intro y hy
    have yin := Fsub (Finset.mem_union_right _ hy)
    have aF : a∈F := Finset.mem_insert_self _ _
    have gEq := gx a aF ab
    have gya : a≤g y := gEq ▸ G.2.1.1.monotoneOn aF yin (yb y hy).1
    exact combine y (g y) (j y) (yb y hy).1 (yb y hy).2 gya (gb y yin)
      (gx _ yin) (gside _ yin) (hs _ (incl _ (Finset.mem_union_right _ hy)) gya)

theorem relative_first_between {ρ a b c : O} (ab : a≤b) (bc : b≤c)
    (r : rel1 ρ a c) : rel1 ρ a b := by
  refine rel1_spec.2 ⟨ab,?_⟩
  intro X Y x y cl
  exact (rel1_spec.1 r).2 X Y x (fun z hz=>⟨(y z hz).1,(y z hz).2.trans_le bc⟩) cl

theorem relative_first_trans {ρ a b c : O} (p : 0<ρ) (r : rel1 ρ a b) (t : rel1 ρ b c) :
    rel1 ρ a c := by
  rcases (rel1_le r).lt_or_eq with ab|rfl
  · exact rel1_spec.2 ⟨(rel1_le r).trans (rel1_le t),
      relative_pull_compose p ab (rel1_le t) (proper_rel1_dvd p ab r) (rel1_spec.1 r).2
        (rel1_spec.1 t).2 (fun _ _ _ _ _ _ _ _ _ _=>trivial)⟩
  · exact t

theorem relative_first_limit {ρ a b : O} (lim : Order.IsSuccLimit b) (ab : a<b)
    (r : ∀ c, a≤c → c<b → rel1 ρ a c) : rel1 ρ a b := by
  classical
  refine rel1_spec.2 ⟨ab.le,?_⟩
  intro X Y x y cl
  have lt : Y.sup id<b := (Finset.sup_lt_iff (zero_le.trans_lt ab)).2 fun z hz=>(y z hz).2
  let c := max a (Y.sup id+1)
  have cb : c<b := max_lt ab (lim.add_one_lt lt)
  exact (rel1_spec.1 (r c (le_max_left _ _) cb)).2 X Y x
    (fun z hz=>⟨(y z hz).1,((Finset.le_sup (f:=id) hz).trans_lt (lt_add_one _)).trans_le (le_max_right _ _)⟩) cl

theorem relative_second_trans {ρ a b c : O} (p : 0<ρ) (r : rel2 ρ a b) (t : rel2 ρ b c) :
    rel2 ρ a c := by
  obtain ⟨ab,u,d⟩ := rel2_spec.1 r
  obtain ⟨bc,w,e⟩ := rel2_spec.1 t
  rcases ab.lt_or_eq with ab|rfl
  · refine rel2_spec.2 ⟨ab.le.trans bc,?_,?_⟩
    · intro X Y xa ya xf yf xy ca
      exact w X Y (fun z hz=>(xa z hz).trans ab) (fun z hz=>(ya z hz).trans ab)
        xf yf xy (u X Y xa ya xf yf xy ca)
    · apply relative_pull_compose p ab bc (proper_rel1_dvd p ab (rel2_le_rel1 r)) d e
      intro y z t ay yc az zb eq side H yc'
      by_cases yb : y<b
      · apply H
        rw [eq yb]
        exact relative_first_between yb.le bc yc'
      · exact H (side (not_lt.mp yb) yc')
  · exact t

end LogicUnity.CrossRepo.DotWilkenHeight
