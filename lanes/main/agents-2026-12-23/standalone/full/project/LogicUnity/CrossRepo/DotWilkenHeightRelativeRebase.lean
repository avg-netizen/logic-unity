-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightRelativeRebase; 95 of 109 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallRelative

/-! # DotWilkenHeightRelativeRebase

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`covering_of_subset_closed`, `relative_cofinal_rebase`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O BinaryRow Cover Cof rel1 rel2)

open RnCarlson2016Part1Sec2

theorem covering_of_subset_closed {ρ : O} {r s : BinaryRow} {X Y : Set O} {g : O→O}
    (C : IsRhoClosed ρ X) (sub : X⊆Y) (G : IsRhoCovering ρ r s Y g) :
    IsRhoCovering ρ r s X g :=
  ⟨C,⟨G.2.1.1.mono sub,fun x hx y hy=>G.2.1.2 x (sub hx) y (sub hy)⟩,
    fun x hx y hy=>G.2.2 x (sub hx) y (sub hy)⟩

private theorem cofinal_finitely_many {ι : Type*} [Fintype ι] {a : O} (a0 : 0<a)
    (Q : ι→O→Prop) (all : ∀ u<a, ∃ i,Q i u)
    (mono : ∀ i {u v},u≤v → Q i v → Q i u) :
    ∃ i,∀ u<a,Q i u := by
  by_contra h
  push Not at h
  choose bound hb bad using h
  let v := Finset.univ.sup bound
  have va : v<a := (Finset.sup_lt_iff a0).2 (fun i _=>hb i)
  obtain ⟨i,hi⟩ := all v va
  exact bad i (mono i (Finset.le_sup (Finset.mem_univ i)) hi)

theorem relative_cofinal_rebase {ρ a : O} (p : 0<ρ) {r s : BinaryRow}
    {X Y : Finset O} (cy : IsRhoClosed ρ (↑Y:Set O)) (C : Cof ρ r s X Y a)
    {d : O} (da : d<a) :
    ∃ g : O→O, Cover ρ r s X Y g ∧
      (∀ y∈Y,d<g y ∧ g y<a) ∧
      IsRhoClosed ρ (↑(Y.image g):Set O) ∧
      Cof ρ r s X (Y.image g) a := by
  let F := X∪Y
  let T := (F→F→Bool) × (F→F→Bool)
  let tbl (g : O→O) : T :=
    ⟨fun i j=>decide (r (g i) (g j)),fun i j=>decide (s (g i) (g j))⟩
  let Q (i : T) (u : O) :=
    ∃ f : O→O, Cover ρ r s X Y f ∧ (∀ y∈Y,u<f y ∧ f y<a) ∧ tbl f=i
  obtain ⟨i,I⟩ := cofinal_finitely_many (zero_le.trans_lt da) Q
    (fun u ua=>let ⟨f,F,H⟩ := C u ua; ⟨tbl f,f,F,H,rfl⟩)
    (fun _ _ _ le ⟨f,F,H,E⟩=>⟨f,F,fun y hy=>⟨le.trans_lt (H y hy).1,(H y hy).2⟩,E⟩)
  obtain ⟨g,G,gd,Et⟩ := I d da
  have Cg : IsRhoClosed ρ (↑(Y.image g):Set O) := by
    have e : (↑(Y.image g):Set O) = g '' ↑Y := by ext z; exact Finset.mem_image
    rw [e]
    exact lemma_2_9_3 p (covering_of_subset_closed cy (fun x hx=>Finset.mem_union_right _ hx) G.1)
  refine ⟨g,G,gd,Cg,?_⟩
  intro u ua
  obtain ⟨f,Ff,fb,Ef⟩ := I u ua
  have eq : tbl g=tbl f := Et.trans Ef.symm
  let A := X∪Y.image g
  have img : ∀ z∈A, ∃ w∈F,g w=z := by
    intro z hz
    rcases Finset.mem_union.mp hz with x|y
    · exact ⟨z,Finset.mem_union_left _ x,G.2 z x⟩
    · obtain ⟨w,wy,rfl⟩ := Finset.mem_image.mp y
      exact ⟨w,Finset.mem_union_right _ wy,rfl⟩
  let pre (z : O) : O := if hz : z∈A then (img z hz).choose else z
  have mem (z : O) (hz : z∈A) : pre z∈F := by rw [show pre z=(img z hz).choose by simp [pre,hz]]; exact (img z hz).choose_spec.1
  have zpre (z : O) (hz : z∈A) : g (pre z)=z := by rw [show pre z=(img z hz).choose by simp [pre,hz]]; exact (img z hz).choose_spec.2
  have imgm (w : O) (hw : w∈F) : g w∈A := by
    rcases Finset.mem_union.mp hw with x|y
    · rw [G.2 _ x]
      exact Finset.mem_union_left _ x
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ y)
  have pin (w : O) (hw : w∈F) : pre (g w)=w :=
    G.1.2.1.1.injOn (mem _ (imgm _ hw)) hw (zpre _ (imgm _ hw))
  have mono (x y : O) (hx : x∈A) (hy : y∈A) (xy : x<y) : pre x<pre y := by
    by_contra! h
    exact xy.not_ge ((zpre y hy).symm.trans_le
      ((G.1.2.1.1.monotoneOn (mem y hy) (mem x hx) h).trans_eq (zpre x hx)))
  let j (z : O) := f (pre z)
  refine ⟨j,⟨⟨?_,⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · have E : (↑A:Set O) = g '' (↑F:Set O) := by
      ext z
      exact ⟨fun hz=>img z hz,fun ⟨w,wm,e⟩=>e ▸ imgm w wm⟩
    exact E.symm ▸ lemma_2_9_3 p G.1
  · intro x hx y hy h
    exact Ff.1.2.1.1 (mem x hx) (mem y hy) (mono x y hx hy h)
  · intro x hx y hy k kh
    have Gp := G.1.2.1.2 (pre x) (mem x hx) (pre y) (mem y hy) k kh
    have Fp := Ff.1.2.1.2 (pre x) (mem x hx) (pre y) (mem y hy) k kh
    rw [zpre x hx,zpre y hy] at Gp
    exact Gp.symm.trans Fp
  · intro x hx y hy
    let u : F := ⟨pre x,mem x hx⟩
    let v : F := ⟨pre y,mem y hy⟩
    have E1 := congrArg (fun k : T=>k.1 u v) eq
    have E2 := congrArg (fun k : T=>k.2 u v) eq
    change decide (r (g (pre x)) (g (pre y)))=decide (r (j x) (j y)) at E1
    change decide (s (g (pre x)) (g (pre y)))=decide (s (j x) (j y)) at E2
    rw [zpre x hx,zpre y hy] at E1 E2
    exact ⟨fun h=>of_decide_eq_true (E1.symm.trans (decide_eq_true h)),
      fun h=>of_decide_eq_true (E2.symm.trans (decide_eq_true h))⟩
  · intro x hx
    have h := pin x (Finset.mem_union_left _ hx)
    rw [G.2 x hx] at h
    change f (pre x)=x
    rw [h,Ff.2 x hx]
  · intro y hy
    obtain ⟨w,wy,rfl⟩ := Finset.mem_image.mp hy
    change u<f (pre (g w)) ∧ f (pre (g w))<a
    rw [pin w (Finset.mem_union_right _ wy)]
    exact fb w wy

end LogicUnity.CrossRepo.DotWilkenHeight
