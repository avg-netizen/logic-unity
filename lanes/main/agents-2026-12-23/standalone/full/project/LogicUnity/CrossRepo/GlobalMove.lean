-- Origin: logic-unity, module LogicUnity.CrossRepo.GlobalMove; 245 of 264 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-11.
import LogicUnity.CrossRepo.CapClosure
import LogicUnity.CrossRepo.GlobalCaps
import LogicUnity.CrossRepo.HigherSourceTransfer
import LogicUnity.CrossRepo.LevelCore
import Proofs.Dec8.IV6AdmissibleFiniteMatching

/-! # GlobalMove

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo:
`one_row_least_unbounded`, `one_row_initial`, `global_epsilon_move`.
-/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8

open scoped Ordinal Classical

private abbrev O := Ordinal.{0}

private noncomputable abbrev μ := epsilonIntersectionMin

variable {R : Rows}

theorem one_row_least_unbounded (hR : presents (· ≤ 1) true R) :
    IsLeast (unboundedRowOne R) epsilonIntersectionMin := by
  rw [←iv6_all_levels_eq_unbounded hR]
  obtain ⟨x,hx⟩ := iv6_intersection_min hR le_rfl
  exact (iv6_exact_remaining x).mp ⟨R,hR,hx⟩ ▸ hx

/-- Below the first unbounded source a first gap would have to be
both terminal in the core and an unbounded source itself. -/
theorem one_row_initial (hR : presents (· ≤ 1) true R) :
    Set.Iio epsilonIntersectionMin ⊆ sourceCore 1 true R := by
  intro z hz
  by_contra no
  obtain ⟨a,⟨ha,miss⟩,H⟩ := wellFounded_lt.has_min {x : O | x < μ ∧
    x ∉ sourceCore 1 true R} ⟨z,hz,no⟩
  have old (x : O) (xa : x<a) : x ∈ sourceCore 1 true R :=
    by_contra (fun h=>H x ⟨xa.trans ha,h⟩ xa)
  by_cases later : ∃ b ∈ sourceCore 1 true R, a < b
  · obtain ⟨b,B,hit,cof⟩ := signed_core_gap hR le_rfl old miss later
    have ab : a<b := B.1.2
    have P := rowOne_strict_principal hR le_rfl ab hit
    have ap := positive_of_strict_rowOne hR le_rfl ab hit
    have C (p : O) (pa : p<a) : ∃ x<a, p<x ∧ R 1 x a := by
      obtain ⟨x,xa,px,h⟩ := cof p pa
      exact ⟨x,xa,px,rowOne_between hR le_rfl xa.le ab.le h⟩
    have ea : (ω:O)^a=a := by
      apply level_zero_limit_closed R a ap
      intro p pa
      obtain ⟨x,xa,px,h⟩ := C p pa
      exact ⟨x,xa,px,(rowOne_double_iff hR (zero_le.trans_lt px)).mp
        (rowOne_between hR le_rfl le_self_add (P xa xa).le h)⟩
    obtain ⟨x,xa,_,h⟩ := C 0 ap
    exact (xa.trans ha).not_ge ((one_row_least_unbounded hR).2
      (iv6_all_levels_eq_unbounded hR ▸ incoming_all_levels hR ea C x xa h))
  apply ha.not_ge
  apply (one_row_least_unbounded hR).2
  intro b ab
  apply (rowOne_iff_finiteCopy hR le_rfl a b).mpr
  refine ⟨ab,?_⟩
  intro F _
  obtain ⟨g,cp,fix⟩ := signed_core_copy R 1 F
  refine ⟨g,fun x hx=>lt_of_le_of_ne (le_of_not_gt (fun lt=>later ⟨_,cp.mem x hx,lt⟩))
    (fun e=>miss (e ▸ cp.mem x hx)),fun x hx xa=>fix x hx (old x xa),?_,cp.row,fun _=>cp.add⟩
  intro x hx y hy
  exact ⟨fun h=>cp.mono.monotoneOn hx hy h,
    fun h=>le_of_not_gt (fun l=>h.not_gt (cp.mono hy hx l))⟩

private theorem double_closed (B : O) :
    MarkerClosed μ (B+B) := by
  intro s q ub
  have L : (ω:O)^s ≤ B := by
    by_contra! h
    exact ub.not_gt ((isPrincipal_add_omega0_opow s) h h)
  by_cases z : s=0
  · subst s
    rw [opow_zero] at q
    have hm := (iv6_intersection_min (presents_canon (· ≤ 1) true) le_rfl).choose_spec.1 0
    exact (q.not_ge (Order.one_le_iff_pos.mpr (epsilon_pos hm))).elim
  exact add_le_add L ((trailingPower_le (pos_of_ne_zero z)).trans ((right_le_opow s one_lt_omega0).trans L))

/-- Compress any finite positive assignment, even when the source has no
exact cap. The artificial ceiling B+B contains all markers needed to
reconstruct valid terms after the copy. -/
theorem positive_below_intersection (hR : presents (· ≤ 1) true R)
    {ι : Type*} [LinearOrder ι] [Fintype ι] (f : ι→O) (S : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (tv : ∀ i∈S,(t i).Valid f)
    (pos : ∀ i∈S,R 1 (f i) ((t i).val f)) :
    ∃ g : ι→O, StrictMono g ∧ (∀ i,(ω:O)^g i=g i) ∧ (∀ i, g i < epsilonIntersectionMin) ∧
      g ≤ f ∧ (∀ i∈S,R 1 (g i) ((t i).val g)) := by
  let B := max μ (max (Finset.univ.sup f) (S.sup (fun i => (t i).val f)))
  have L : μ ≤ B := le_max_left _ _
  have A (i : ι) : f i ≤ B+B :=
    (Finset.le_sup (f:=f) (Finset.mem_univ i)).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans le_self_add)
  have H (i : ι) (hi : i∈S) : (t i).val f ≤ B+B :=
    (Finset.le_sup (f:=fun i => (t i).val f) hi).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans le_self_add)
  have M := (one_row_least_unbounded hR).1
  have eps : (ω:O)^μ=μ := unbounded_subset_all_levels hR M 0
  obtain ⟨g,gm,ge,P,fix,_,high⟩ := lower_interval_of_marker_closed hR S t fm fe eps
    (epsilon_pos eps) (add_le_add L L) (double_closed B)
    (M _ ((L.trans le_self_add).trans (le_succ _))) tv (fun i hi _ _=>H i hi) pos
  have G (i : ι) : g i<μ ∧ g i≤f i := by
    rcases lt_or_ge (f i) μ with hi | hi
    · rw [fix i hi]; exact ⟨hi,le_rfl⟩
    · have k := (high i hi (A i)).2
      exact ⟨k,k.le.trans hi⟩
  exact ⟨g,gm,ge,fun i=>(G i).1,fun i=>(G i).2,P⟩

private theorem choose_endpoints (hR : presents (· ≤ 1) true R) (F : Finset O) :
    ∃ C : O→O, ∀ x∈F, R 1 x (C x) ∧
      (x∉unboundedRowOne R → RowOneExactCap R x (C x)) ∧
      (x∈unboundedRowOne R → ∀ y∈F,y≤C x) := by
  suffices H : ∀ x : O, ∃ c : O, x ∈ F → R 1 x c ∧
      (x∉unboundedRowOne R → RowOneExactCap R x c) ∧
      (x∈unboundedRowOne R → ∀ y∈F,y≤c) from Classical.axiomOfChoice H
  intro x
  by_cases h : x ∈ unboundedRowOne R
  · refine ⟨F.sup id,fun hx=>⟨h _ (Finset.le_sup (f:=id) hx),fun t=>(t h).elim,?_⟩⟩
    exact fun _ _ hy=>Finset.le_sup (f:=id) hy
  obtain ⟨c,xc,E⟩ := oneBlock_failure_exact_cut hR
    (fun H=>h ((oneBlockClosed_iff_unbounded hR x).mp H))
  exact ⟨c,fun _=>⟨(E _ xc).mpr le_rfl,fun _=>⟨xc,E⟩,fun k=>(h k).elim⟩⟩

/-- Turn a simultaneous placement rule on finite ordered epsilon atoms
into a signed move on arbitrary samples. The relation L records the
desired bound on each image and any fixed atoms. Only sources with
a strictly larger test in the sample need a reach constraint. -/
theorem signed_epsilon_placement_of_mem (hR : presents (· ≤ 1) true R) (F : Finset O)
    (L : O → O → Prop)
    (place : ∀ {ι : Type 1} [LinearOrder ι] [Fintype ι] (f : ι→O)
      (S U : Finset ι) (t : ι→EpsTerm ι), StrictMono f → (∀ i,(ω:O)^f i=f i) →
      (∀ i∈S ∪ U,(t i).Valid f) → (∀ i∈S,RowOneExactCap R (f i) ((t i).val f)) →
      (∀ i∈U,f i∈unboundedRowOne R) → (∀ i∈S ∪ U,R 1 (f i) ((t i).val f)) →
      (∀ i∈S ∪ U,f i∈F ∧ ∃ z∈F,f i<z) →
      ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧ (∀ i,L (f i) (h i)) ∧
        (∀ i∈S ∪ U,R 1 (h i) ((t i).val h)) ∧
        ∀ i∈S,RowOneExactCap R (h i) ((t i).val h)) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, L i.val.val (g i)) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  obtain ⟨C,c⟩ := choose_endpoints hR F
  let E := (F ∪ F.image C).biUnion (fun x => (EpsTerm.code x).support)
  let I := {i : EpsilonAtom // i∈E}
  let f : I → O := fun i=>i.val.val
  have fm : StrictMono f := fun _ _ h=>h
  have fe (i : I) : (ω:O)^f i=f i := i.val.property
  have base (x : O) (hx : x∈F) : (EpsTerm.code x).support ⊆ E :=
    fun _ h=>Finset.mem_biUnion.mpr ⟨x,Finset.mem_union_left _ hx,h⟩
  have cap (x : O) (hx : x∈F) : (EpsTerm.code (C x)).support ⊆ E :=
    fun _ h=>Finset.mem_biUnion.mpr ⟨C x,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx),h⟩
  let active (i : I) := f i∈F ∧ ∃ z∈F,f i<z
  let S := Finset.univ.filter (fun i : I=>active i ∧ f i∉unboundedRowOne R)
  let U := Finset.univ.filter (fun i : I=>active i ∧ f i∈unboundedRowOne R)
  have inside (i : I) : i∈S∪U ↔ active i := by
    simp [S,U,←and_or_left]
    exact fun _ => Classical.em _ |>.symm
  let t (i : I) := if h : f i∈F then
      (EpsTerm.code (C (f i))).restrict E (cap _ h) else .zero
  have eval (i : I) (hi : f i∈F) (g : I→O) :
      (t i).val g = moveByEpsilon E g (C (f i)) := by
    rw [moveByEpsilon_apply (cap _ hi)]
    exact congrArg (fun s : EpsTerm I=>s.val g) (dif_pos hi)
  have V (i : I) (hi : i∈S∪U) : (t i).Valid f := by
    dsimp only [t]
    rw [dif_pos ((inside i).mp hi).1]
    exact (EpsTerm.valid_restrict Subtype.val _ E _).mpr (EpsTerm.code_valid _)
  have T (i : I) (hi : f i∈F) : (t i).val f=C (f i) := by
    dsimp only [t]
    rw [dif_pos hi,EpsTerm.val_restrict Subtype.val _ E _,EpsTerm.val_code]
  have pos (i : I) (hi : i∈S∪U) : R 1 (f i) ((t i).val f) := by
    have h := ((inside i).mp hi).1
    rw [T i h]
    exact (c _ h).1
  have exactS (i : I) (hi : i∈S) : RowOneExactCap R (f i) ((t i).val f) := by
    obtain ⟨⟨h,_⟩,k⟩ := (Finset.mem_filter.mp hi).2
    rw [T i h]
    exact (c _ h).2.1 k
  obtain ⟨h,hm,he,B,H,A⟩ := place f S U t fm fe V exactS
    (fun _ hi=>(Finset.mem_filter.mp hi).2.2) pos (fun i=>(inside i).mp)
  refine ⟨E,h,hm,he,B,base,?_⟩
  intro x hx y hy xe
  by_cases same : x=y
  · subst y
    exact iff_of_true (row_reflexive hR Nat.one_pos le_rfl _) (row_reflexive hR Nat.one_pos le_rfl _)
  let u : EpsilonAtom := ⟨x,xe⟩
  have uE : u∈E := by
    apply base x hx
    rw [show x=u.val from rfl,EpsTerm.code_eps]
    exact Finset.mem_singleton_self _
  let i : I := ⟨u,uE⟩
  have L := moveByEpsilon_le_iff_of_support h hm he (base x hx) (base y hy)
  have M := moveByEpsilon_le_iff_of_support h hm he (base y hy) (cap x hx)
  have eq : moveByEpsilon E h x = h i := moveByEpsilon_atom i
  rw [eq] at L ⊢
  by_cases xy : x≤y
  · have test : active i := ⟨hx,y,hy,lt_of_le_of_ne xy same⟩
    have mh := L.mp xy
    have val : (t i).val h = moveByEpsilon E h (C x) := eval i hx h
    by_cases ub : x∈unboundedRowOne R
    · have reach := H i ((inside i).mpr test)
      rw [val] at reach
      exact iff_of_true (ub y xy) (rowOne_between hR le_rfl mh
        (M.mp ((c x hx).2.2 ub y hy)) reach)
    · have exactH := A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,test,ub⟩)
      rw [val] at exactH
      exact ((c x hx).2.1 ub).2 y xy |>.trans (M.trans (exactH.2 _ mh).symm)
  · exact iff_of_false (fun e=>xy (presented_row_le hR le_rfl e))
      (fun e=>xy (L.mpr (presented_row_le hR le_rfl e)))

/-- Specialization for placements independent of the sample membership
of the selected sources. -/
theorem signed_epsilon_placement (hR : presents (· ≤ 1) true R) (F : Finset O)
    (L : O → O → Prop)
    (place : ∀ {ι : Type 1} [LinearOrder ι] [Fintype ι] (f : ι→O)
      (S U : Finset ι) (t : ι→EpsTerm ι), StrictMono f → (∀ i,(ω:O)^f i=f i) →
      (∀ i∈S ∪ U,(t i).Valid f) → (∀ i∈S,RowOneExactCap R (f i) ((t i).val f)) →
      (∀ i∈U,f i∈unboundedRowOne R) → (∀ i∈S ∪ U,R 1 (f i) ((t i).val f)) →
      ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧ (∀ i,L (f i) (h i)) ∧
        (∀ i∈S ∪ U,R 1 (h i) ((t i).val h)) ∧
        ∀ i∈S,RowOneExactCap R (h i) ((t i).val h)) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, L i.val.val (g i)) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  apply signed_epsilon_placement_of_mem hR F L
  intro ι _ _ f S U t fm fe tv caps ub pos _
  exact place f S U t fm fe tv caps ub pos

/-- Downward specialization for minimality arguments. -/
theorem epsilon_move_of_placement (hR : presents (· ≤ 1) true R) (F : Finset O)
    (L : O → O → Prop)
    (place : ∀ {ι : Type 1} [LinearOrder ι] [Fintype ι] (f : ι→O)
      (S U : Finset ι) (t : ι→EpsTerm ι), StrictMono f → (∀ i,(ω:O)^f i=f i) →
      (∀ i∈S ∪ U,(t i).Valid f) → (∀ i∈S,RowOneExactCap R (f i) ((t i).val f)) →
      (∀ i∈U,f i∈unboundedRowOne R) → (∀ i∈S ∪ U,R 1 (f i) ((t i).val f)) →
      ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧ (∀ i,L (f i) (h i)) ∧
        h≤f ∧ (∀ i∈S ∪ U,R 1 (h i) ((t i).val h)) ∧
        ∀ i∈S,RowOneExactCap R (h i) ((t i).val h)) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, L i.val.val (g i)) ∧ (∀ i, g i ≤ i.val.val) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  obtain ⟨E,g,gm,ge,K,S,T⟩ := signed_epsilon_placement hR F (fun x y=>L x y ∧ y≤x) (by
    intro ι _ _ f S U t fm fe tv caps ub pos
    obtain ⟨g,gm,ge,K,le,P,A⟩ := place f S U t fm fe tv caps ub pos
    exact ⟨g,gm,ge,fun i=>⟨K i,le i⟩,P,A⟩)
  exact ⟨E,g,gm,ge,fun i=>(K i).1,fun i=>(K i).2,S,T⟩

/-- An arbitrary finite sample has a downward assignment into the open
initial segment below μ. Every epsilon-source test is reflected as well
as preserved, including tests at originally unbounded sources. -/
theorem global_epsilon_move (hR : presents (· ≤ 1) true R) (F : Finset O) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i = g i) ∧
      (∀ i, g i < epsilonIntersectionMin) ∧ (∀ i, g i ≤ i.val.val) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω : O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  apply epsilon_move_of_placement hR F (fun _ y=>y<μ)
  intro ι _ _ f S U t fm fe V exactS ub pos
  obtain ⟨g,gm,ge,gb,gf,P⟩ := positive_below_intersection hR f (S∪U) t fm fe V pos
  obtain ⟨h,hm,he,H,hg,A⟩ := simultaneous_global_caps hR S U t fm fe V exactS ub gm ge P
  exact ⟨h,hm,he,fun i=>(hg i).trans_lt (gb i),hg.trans gf,H,A⟩

end LogicUnity.CrossRepo
