-- Origin: logic-unity, module LogicUnity.CrossRepo.LevelCore; 192 of 415 lines, cut by cut.py.
-- Author: GPT-6.3 Astra in Codex (log of round X0015, in which the commit was made).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.Tactic
import Proofs.N61.AdditiveAnchors
import Proofs.N61.FiniteSourceBridge

/-! # LevelCore

12 of the 33 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo:
`CoreCopy`, `signed_core_copy`, `signed_core_strict_above`, `signed_core_gap`.
-/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61

open scoped Ordinal Classical

private abbrev O := Ordinal.{0}

variable {R : Rows} {n m : ℕ} {a b : O} {S T : Finset O}

/-- The extra condition on decomposability is hereditary under restriction.
It is recovered from the closedness of the image of the *whole* sample. -/
structure CoreCopy (R : Rows) (n : ℕ) (S : Finset O) (g : O → O) : Prop where
  mono : StrictMonoOn g (S : Set O)
  zero : ∀ x ∈ S, x = 0 ↔ g x = 0
  add : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y=z ↔ g x+g y=g z
  row : ∀ j ≤ n, ∀ x ∈ S, ∀ y ∈ S, R j x y ↔ R j (g x) (g y)
  split : ∀ x ∈ S, (∃ u v, u<g x ∧ v<g x ∧ u+v=g x) → ∃ u v, u<x ∧ v<x ∧ u+v=x
  down : ∀ x ∈ S, g x ≤ x
  mem : ∀ x ∈ S, g x ∈ sourceCore n true R

theorem CoreCopy.restrict {g : O → O} (cp : CoreCopy R n T g) (st : S ⊆ T) :
    CoreCopy R n S g :=
  ⟨fun _ h _ k => cp.mono (st h) (st k), fun _ h => cp.zero _ (st h),
    fun _ h _ k _ l => cp.add _ (st h) _ (st k) _ (st l),
    fun j hj _ h _ k => cp.row j hj _ (st h) _ (st k),
    fun _ h => cp.split _ (st h),fun _ h => cp.down _ (st h),fun _ h => cp.mem _ (st h)⟩

private theorem close_point (a : O) : ∃ T : Finset O, a ∈ T ∧ AddClosed (T : Set O) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h : ∃ x y, x<a ∧ y<a ∧ x+y=a
    · obtain ⟨x,y,hx,hy,eq⟩ := h
      obtain ⟨X,mx,C⟩ := ih x hx
      obtain ⟨Y,my,D⟩ := ih y hy
      exact ⟨insert (x+y) (X ∪ Y),eq ▸ Finset.mem_insert_self _ _,
        addClosed_insert_sum (addClosed_union C D) (Finset.mem_union_left _ mx)
          (Finset.mem_union_right _ my)⟩
    · refine ⟨{a},by simp,?_⟩
      intro x hx hd
      exact (h ((Finset.mem_singleton.mp hx) ▸ hd)).elim

private theorem close_finite (S : Finset O) : ∃ T : Finset O, S ⊆ T ∧ AddClosed (T : Set O) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simp [AddClosed]⟩
  | @insert a S _ ih =>
    obtain ⟨T,st,C⟩ := ih
    obtain ⟨A,ma,D⟩ := close_point a
    exact ⟨A ∪ T,Finset.insert_subset (Finset.mem_union_left _ ma)
      (st.trans Finset.subset_union_right),addClosed_union D C⟩

/-- Closing a sample under summands and minimizing it never requires
raising its largest coordinate. All copied points occur together. -/
theorem signed_sample_bounded (R : Rows) (n : ℕ) (S : Finset O) {B : O}
    (bound : ∀ x∈S, x≤B) :
    ∃ g, CoreCopy R n S g ∧ ∃ m d, ∃ q : Fin m → O,
      SignedMinimal R n true d q ∧ (∀ j, q j ≤ B) ∧ ∀ x∈S, g x ∈ Set.range q := by
  obtain ⟨U,su,C'⟩ := close_finite S
  let T := U.filter (· ≤ B)
  have st : S ⊆ T := fun _ hx=>Finset.mem_filter.mpr ⟨su hx,bound _ hx⟩
  have C : AddClosed (T : Set O) := by
    intro x hx D
    obtain ⟨xu,xb⟩ := Finset.mem_filter.mp hx
    obtain ⟨y,yu,z,zu,yx,zx,e⟩ := C' x xu D
    exact ⟨y,Finset.mem_filter.mpr ⟨yu,yx.le.trans xb⟩,
      z,Finset.mem_filter.mpr ⟨zu,zx.le.trans xb⟩,yx,zx,e⟩
  let e := T.orderIsoOfFin rfl
  let f : Fin T.card → O := T.orderEmbOfFin rfl
  have hf : StrictMono f := (T.orderEmbOfFin rfl).strictMono
  have hfT : Set.range f = (T : Set O) := T.range_orderEmbOfFin rfl
  have ok : RealizesSigned R n true (signedDiagram R n true f) f :=
    ⟨hf,fun _ => hfT.symm ▸ C,rfl⟩
  obtain ⟨q,hq,le⟩ := exists_signed_minimal_below ok
  let g : O → O := fun x => if hx : x ∈ T then q (e.symm ⟨x,hx⟩) else 0
  have gs (x : O) (hx : x ∈ T) : g x=q (e.symm ⟨x,hx⟩) := dif_pos hx
  have fs (x : O) (hx : x ∈ T) : f (e.symm ⟨x,hx⟩)=x := by
    change (e (e.symm ⟨x,hx⟩)).val=x
    rw [e.apply_symm_apply]
  obtain ⟨row,aux⟩ := (signedDiagram_exact (R:=R) (n:=n) (f:=q) (g:=f)).mp hq.1.2.2
  obtain ⟨zero,add⟩ := aux rfl
  have small (i : Fin T.card) : q i ≤ B := by
    have mem : f i ∈ T := show f i ∈ (T : Set O) from hfT ▸ Set.mem_range_self i
    exact (le i).trans (Finset.mem_filter.mp mem).2
  refine ⟨g,CoreCopy.restrict (T:=T) ?_ st,_,_,q,hq,small,
    fun x hx=>⟨_,(gs _ (st hx)).symm⟩⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy h
    rw [gs _ hx,gs _ hy]
    exact hq.1.1 (e.symm.strictMono h)
  · intro x hx
    rw [gs _ hx]
    simpa only [fs x hx] using (zero (e.symm ⟨x,hx⟩)).symm
  · intro x hx y hy z hz
    rw [gs _ hx,gs _ hy,gs _ hz]
    simpa only [fs x hx,fs y hy,fs z hz] using
      (add (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩) (e.symm ⟨z,hz⟩)).symm
  · intro j hj x hx y hy
    rw [gs _ hx,gs _ hy]
    simpa only [fs x hx,fs y hy] using
      (row ⟨j,Nat.lt_succ_of_le hj⟩ (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩)).symm
  · intro x hx hd
    let i := e.symm ⟨x,hx⟩
    rw [gs x hx] at hd
    obtain ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,hj,hk,h⟩ := hq.1.2.1 rfl (q i) ⟨i,rfl⟩ hd
    have bound (l : Fin T.card) (hl : q l < q i) : f l < x :=
      (hf (hq.1.1.lt_iff_lt.mp hl)).trans_eq (fs x hx)
    exact ⟨f j,f k,bound j hj,bound k hk,((add j k i).mp h).trans (fs x hx)⟩
  · intro x hx
    rw [gs x hx]
    exact (le _).trans_eq (fs x hx)
  · intro x hx
    exact ⟨_,_,q,hq,_,(gs _ hx).symm⟩

theorem CoreCopy.fixes {g : O → O} (cp : CoreCopy R n S g)
    {f : Fin m → O} {d : SignedDiagram n m} (hf : SignedMinimal R n true d f)
    (inc : ∀ i, f i ∈ S) : g ∘ f = f := by
  have mono : StrictMono (g ∘ f) := fun i j h => cp.mono (inc i) (inc j) (hf.1.1 h)
  apply hf.2 _ _ (fun i => cp.down _ (inc i))
  refine ⟨mono,?_,Eq.trans ?_ hf.1.2.2⟩
  · rintro _ _ ⟨i,rfl⟩ hd
    obtain ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,hj,hk,h⟩ := hf.1.2.1 rfl (f i) ⟨i,rfl⟩
      (cp.split _ (inc i) hd)
    exact ⟨g (f j),⟨j,rfl⟩,g (f k),⟨k,rfl⟩,cp.mono (inc j) (inc i) hj,
      cp.mono (inc k) (inc i) hk,(cp.add _ (inc j) _ (inc k) _ (inc i)).mp h⟩
  · exact signedDiagram_exact.mpr ⟨fun j i k =>
      (cp.row j (Nat.le_of_lt_succ j.isLt) _ (inc i) _ (inc k)).symm,fun _ =>
        ⟨fun i => (cp.zero _ (inc i)).symm,fun i j k =>
          (cp.add _ (inc i) _ (inc j) _ (inc k)).symm⟩⟩

private theorem fixing_support (R : Rows) (n : ℕ) (S : Finset O) :
    ∃ T : Finset O, S ⊆ T ∧
      ∀ g, CoreCopy R n T g → ∀ x ∈ S, x ∈ sourceCore n true R → g x=x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨T,st,fix⟩ := ih
    by_cases h : a ∈ sourceCore n true R
    · obtain ⟨m,d,f,H,i,rfl⟩ := h
      let U := Finset.univ.image f ∪ T
      have iu (j : Fin m) : f j ∈ U :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have tu : T ⊆ U := Finset.subset_union_right
      refine ⟨U,Finset.insert_subset (iu i) (st.trans tu),?_⟩
      intro g cp x hx hc
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact congrFun (cp.fixes H iu) i
      · exact fix g (cp.restrict tu) x hx hc
    · refine ⟨insert a T,Finset.insert_subset (Finset.mem_insert_self _ _)
        (fun _ hx=>Finset.mem_insert_of_mem (st hx)),?_⟩
      intro g cp x hx hc
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact (h hc).elim
      · exact fix g (cp.restrict (fun _ ht=>Finset.mem_insert_of_mem ht)) x hx hc

/-- Every finite sample has a signed copy inside the actual core,
coordinatewise below the sample and fixing all its core coordinates.
The sample need not be additively closed. -/
theorem signed_core_copy (R : Rows) (n : ℕ) (S : Finset O) :
    ∃ g, CoreCopy R n S g ∧ ∀ x ∈ S, x ∈ sourceCore n true R → g x=x := by
  obtain ⟨T,st,F⟩ := fixing_support R n S
  obtain ⟨g,cp,_⟩ := signed_sample_bounded R n T (B:=T.sup id)
    (fun _ hx=>Finset.le_sup (f:=id) hx)
  exact ⟨g,cp.restrict st,F g cp⟩

/-- Strict sources occur again above every core parameter. In particular
the row-two test cannot be lost when passing to the signed core. -/
theorem signed_core_strict_above (hR : presents (· ≤ n) true R)
    {j : ℕ} (hj : 0 < j) (hn : j ≤ n) (ha : a ∈ sourceCore n true R) :
    ∃ x ∈ sourceCore n true R, ∃ y ∈ sourceCore n true R, a < x ∧ x < y ∧ R j x y := by
  obtain ⟨x,ax,hx⟩ := exists_reflecting_above R (· ≤ n) true a
  obtain ⟨y,xy,hy⟩ := exists_reflecting_above R (· ≤ n) true x
  have edge := presenting_row_of_closed hR xy.le hx hy hj hn
  obtain ⟨g,cp,F⟩ := signed_core_copy R n {a,x,y}
  have H := cp.mono (show a ∈ ({a,x,y} : Finset O) by simp) (by simp) ax
  rw [F a (by simp) ha] at H
  exact ⟨g x,cp.mem x (by simp),g y,cp.mem y (by simp),H,cp.mono (by simp) (by simp) xy,
    (cp.row j hn x (by simp) y (by simp)).mp edge⟩

private theorem gap_reach (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (old : ∀ x < a, x ∈ sourceCore n true R)
    (gap : ∀ x < b, x ∈ sourceCore n true R → x < a) (ab : a < b) : R 1 a b := by
  apply (rowOne_iff_finiteCopy hR hn a b).mpr
  refine ⟨ab.le,?_⟩
  intro S B
  obtain ⟨g,cp,F⟩ := signed_core_copy R n S
  refine ⟨g,fun x hx=>gap _ ((cp.down x hx).trans_lt (B x hx)) (cp.mem x hx),
    fun x hx xa=>F x hx (old x xa),?_,cp.row,fun _=>cp.add⟩
  intro x hx y hy
  exact ⟨fun h=>cp.mono.monotoneOn hx hy h,
    fun h=>le_of_not_gt (fun l=>h.not_gt (cp.mono hy hx l))⟩

/-- At the first missing point below a later core coordinate, the
next core coordinate has cofinally many incoming edges below the gap. -/
theorem signed_core_gap (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (old : ∀ x < a, x ∈ sourceCore n true R) (miss : a ∉ sourceCore n true R)
    (later : ∃ b ∈ sourceCore n true R, a < b) :
    ∃ b, IsLeast (sourceCore n true R ∩ Set.Ioi a) b ∧ R 1 a b ∧
      ∀ p < a, ∃ x < a, p < x ∧ R 1 x b := by
  obtain ⟨t,mt,at'⟩ := later
  obtain ⟨b,hb,H⟩ := wellFounded_lt.has_min (sourceCore n true R ∩ Set.Ioi a) ⟨t,mt,at'⟩
  have gap (x : O) (xb : x < b) (mx : x ∈ sourceCore n true R) : x < a := by
    exact lt_of_le_of_ne (le_of_not_gt (fun h=>H x ⟨mx,h⟩ xb)) (fun e=>miss (e ▸ mx))
  have hit := gap_reach hR hn old gap hb.2
  refine ⟨b,⟨hb,fun x hx=>le_of_not_gt (H x hx)⟩,hit,?_⟩
  intro p pa
  obtain ⟨g,cp,F⟩ := signed_core_copy R n {p,a,b}
  have lower := cp.mono (show p ∈ ({p,a,b} : Finset O) by simp) (by simp) pa
  rw [F p (by simp) (old p pa)] at lower
  have edge := (cp.row 1 hn a (by simp) b (by simp)).mp hit
  rw [F b (by simp) hb.1] at edge
  exact ⟨g a,gap _ ((cp.down a (by simp)).trans_lt hb.2) (cp.mem a (by simp)),lower,edge⟩

end LogicUnity.CrossRepo
