-- Origin: logic-unity, module LogicUnity.CrossRepo.CapCeiling; 172 of 194 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-11.
import LogicUnity.CrossRepo.CrossingPlacement

/-! # CapCeiling

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo:
`positive_minimal`, `simultaneous_below`.
-/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61

open scoped Ordinal Classical

universe u

private abbrev O := Ordinal.{0}

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {R : Rows}

/-- Minimize a finite family of positive reach constraints below a given
assignment, respecting its fixed prefix at the floor. -/
theorem positive_minimal {g : ι→O} {p : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g)) :
    ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧
      (∀ i∈S,R 1 (h i) ((t i).val h)) ∧ h≤g ∧
      (∀ i,g i≤p → h i=g i) ∧ (∀ i,p<g i → p<h i) ∧
      ∀ k : ι→O, StrictMono k → (∀ i,(ω:O)^k i=k i) →
        (∀ i∈S,R 1 (k i) ((t i).val k)) → (∀ i,h i≤p → k i=h i) →
        (∀ i,p<h i → p<k i) → ¬k<h := by
  let D : Set (ι→O) := {h | StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧
      (∀ i∈S,R 1 (h i) ((t i).val h)) ∧ h≤g ∧
      (∀ i,g i≤p → h i=g i) ∧ (∀ i,p<g i → p<h i)}
  obtain ⟨h,⟨hm,he,hp,le,fix,high⟩,min⟩ := wellFounded_lt.has_min D
    ⟨g,gm,ge,pos,le_rfl,fun _ _=>rfl,fun _ a=>a⟩
  refine ⟨h,hm,he,hp,le,fix,high,?_⟩
  intro k km ke kp fixed higher kh
  exact min k ⟨km,ke,kp,kh.le.trans le,
    fun i ip=>(fixed i ((le i).trans ip)).trans (fix i ip),
    fun i pi=>higher i (high i pi)⟩ kh

omit [Fintype ι] in
theorem lower_one (hR : presents (·≤1) true R)
    {f g : ι→O} {p y : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i) (tv : ∀ i∈S,(t i).Valid f)
    (caps : ∀ i∈S,RowOneExactCap R (f i) ((t i).val f))
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (j : ι) (py : p<y) (ye : (ω:O)^y=y) (yj : y≤g j) (before : ∀ i,i<j → g i<y) :
    ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧
      (∀ i∈S.erase j,R 1 (h i) ((t i).val h)) ∧ h≤g ∧
      (∀ i,g i≤p → h i=g i) ∧ (∀ i,p<g i → p<h i) ∧ h j=y ∧ ∀ i, i≠j → h i=g i := by
  let h := Function.update g j y
  have hj : h j=y := Function.update_self _ _ _
  have eq (i : ι) (n : i≠j) : h i=g i := Function.update_of_ne n _ _
  have le : h≤g := by
    intro i
    by_cases e : i=j
    · subst i
      exact hj.trans_le yj
    · exact (eq i e).le
  have hm : StrictMono h := by
    intro i k ik
    by_cases e : k=j
    · subst k
      exact (le i).trans_lt ((before i ik).trans_eq hj.symm)
    · exact (le i).trans_lt ((gm ik).trans_eq (eq k e).symm)
  have he (i : ι) : (ω:O)^h i=h i := by
    by_cases e : i=j
    · subst i
      rwa [hj]
    · rw [eq i e,ge]
  refine ⟨h,hm,he,?_,le,fun i ip=>eq i (fun e=>py.not_ge (yj.trans (e ▸ ip))),?_,hj,eq⟩
  · intro i hmem
    obtain ⟨ne,is'⟩ := Finset.mem_erase.mp hmem
    have iv := tv i is'
    have bound : h i≤(t i).val h := le_of_not_gt
      ((EpsTerm.lt_transport fm hm fe he iv
        (show (EpsTerm.eps i).Valid f from trivial) (EpsTerm.transfer_valid fm hm fe he _ iv)
        (show (EpsTerm.eps i).Valid h from trivial)).not.mp (caps i is').1.not_gt)
    apply rowOne_between hR le_rfl bound ((t i).val_mono_atoms le)
    rw [eq i ne]
    exact pos i is'
  · intro i pi
    by_cases e : i=j
    · exact py.trans_eq (e ▸ hj.symm)
    · exact pi.trans_eq (eq i e).symm

set_option maxHeartbeats 1500000 in
private theorem minimal_prefix (hR : presents (·≤1) true R)
    {f g : ι→O} {p B : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (tv : ∀ i∈S,(t i).Valid f)
    (caps : ∀ i∈S,RowOneExactCap R (f i) ((t i).val f))
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (minimal : ∀ h : ι→O, StrictMono h → (∀ i,(ω:O)^h i=h i) →
      (∀ i∈S,R 1 (h i) ((t i).val h)) → (∀ i,g i≤p → h i=g i) →
      (∀ i,p<g i → p<h i) → ¬h<g)
    (n : ℕ) (pB : p<B) (b : B∈level R n) (q : O)
    (low : ∀ i,f i≤q → p<g i → f i∉level R n) :
    ∀ i,f i≤q → g i<B := by
  induction n generalizing g p B S q with
  | zero =>
    intro i iq
    exact lt_of_not_ge fun bi=>low i iq (pB.trans_le bi) (fe i)
  | succ n ih =>
    intro i iq
    by_contra! bi
    let A := Finset.univ.filter (fun k=>B≤g k)
    have ai : i∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bi⟩
    let j := A.min' ⟨i,ai⟩
    have bj : B≤g j := (Finset.mem_filter.mp (show j∈A from Finset.min'_mem _ _)).2
    have before (k : ι) (kj : k<j) : g k<B :=
      lt_of_not_ge fun bk=>kj.not_ge (Finset.min'_le A k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bk⟩))
    have pj := pB.trans_le bj
    have jlow := low j ((fm.monotone (Finset.min'_le A i ai)).trans iq) pj
    have js : j∈S := by
      by_contra no
      let D := Finset.univ.filter (fun k=>k<j)
      have sb : D.sup g<B := (Finset.sup_lt_iff (epsilon_pos (level_epsilon _ b))).mpr
        fun k kd=>before k (Finset.mem_filter.mp kd).2
      obtain ⟨y,yb,hy,yl⟩ := level_succ_cofinal hR b _ (max_lt pB sb)
      obtain ⟨h,hm,he,hp,le,fix,high,hj,_⟩ := lower_one hR S t fm fe tv caps gm ge pos j
        ((le_max_left _ _).trans_lt hy) (level_epsilon _ yl) (yb.le.trans bj)
        (fun k kj=>(Finset.le_sup (f:=g) (show k∈D from Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,kj⟩)).trans_lt ((le_max_right _ _).trans_lt hy))
      rw [Finset.erase_eq_of_notMem no] at hp
      exact minimal h hm he hp fix high ⟨le,fun gh=>(hj.trans_lt (yb.trans_le bj)).not_ge (gh j)⟩
    -- Place j at B and temporarily omit only its own reach condition.
    obtain ⟨w,wm,we,wp,wg,wfix,whigh,wj,_⟩ :=
      lower_one hR S t fm fe tv caps gm ge pos j pB (level_epsilon _ b) bj before
    obtain ⟨h,hm,he,hp,hw,hfix,hhigh,hmin⟩ :=
      positive_minimal (p:=B) (S.erase j) t wm we wp
    have hj : h j=B := (hfix j wj.le).trans wj
    let L := nextEpsLevel hR B n
    have nxt := nextEpsLevel_isLeast hR B n
    have reach : R 1 B L := by
      obtain ⟨_,_,least,r⟩ := b
      change R 1 B (nextEpsLevel hR B n)
      exact (least.unique nxt) ▸ r
    have cap := caps j js
    have lower (k : ι) (kc : f k≤(t j).val f) (bk : B<h k) : f k∉level R n := by
      have jk := fm (hm.lt_iff_lt.mp (hj.trans_lt bk))
      exact fun kl=>jlow (reach_level_raises hR n jk kl ((cap.2 _ jk.le).mpr kc))
    have bound := ih (S.erase j)
      (fun k ks=>tv k (Finset.mem_of_mem_erase ks))
      (fun k ks=>caps k (Finset.mem_of_mem_erase ks))
      hm he hp hmin nxt.1.2 nxt.1.1 ((t j).val f) lower
    have small : (t j).val h<L :=
      (t j).val_below_epsilon_of_atoms (level_epsilon _ nxt.1.1) h
        (fun k ks=>bound k (EpsTerm.atom_le_val _ (tv j js) ks))
    have start : h j≤(t j).val h := le_of_not_gt
      ((EpsTerm.lt_transport fm hm fe he (tv j js)
        (show (EpsTerm.eps j).Valid f from trivial) (EpsTerm.transfer_valid fm hm fe he _ (tv j js))
        (show (EpsTerm.eps j).Valid h from trivial)).not.mp cap.1.not_gt)
    have all (k : ι) (ks : k∈S) : R 1 (h k) ((t k).val h) := by
      by_cases e : k=j
      · subst k
        exact rowOne_between hR le_rfl start small.le (hj.symm ▸ reach)
      · exact hp k (Finset.mem_erase.mpr ⟨e,ks⟩)
    have fix (k : ι) (kp : g k≤p) : h k=g k :=
      (hfix k ((wg k).trans (kp.trans pB.le))).trans (wfix k kp)
    have high (k : ι) (pk : p<g k) : p<h k := by
      rcases le_or_gt (w k) B with kb|bk
      · exact (whigh k pk).trans_eq (hfix k kb).symm
      · exact pB.trans (hhigh k bk)
    have eq : h=g := le_antisymm (hw.trans wg)
      (by_contra fun no=>minimal h hm he all fix high ⟨hw.trans wg,no⟩)
    subst g
    have exactJ := simultaneous_exact_of_minimal hR S t fm fe tv caps gm ge pos minimal j js pj
    exact small.not_ge ((exactJ.2 L (hj.trans_le nxt.1.2.le)).mp (hj.symm ▸ reach))

/-- Starting from a positive ordered assignment, fix all atoms at or
below p. If each remaining source atom lies outside level n in the
original diagram, simultaneously realize its selected exact cap and
place all atoms below any specified level-n ceiling above p. -/
theorem simultaneous_below (hR : presents (·≤1) true R)
    {f g : ι→O} {p B : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (tv : ∀ i∈S,(t i).Valid f)
    (caps : ∀ i∈S,RowOneExactCap R (f i) ((t i).val f))
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (n : ℕ) (pB : p<B) (b : B∈level R n) (low : ∀ i,p<g i → f i∉level R n) :
    ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧
      (∀ i,g i≤p → h i=g i) ∧ (∀ i,p<g i → p<h i) ∧ (∀ i,h i<B) ∧
      (∀ i∈S,p<h i → RowOneExactCap R (h i) ((t i).val h)) := by
  obtain ⟨h,hm,he,hp,le,fix,high,hmin⟩ := positive_minimal (p:=p) S t gm ge pos
  refine ⟨h,hm,he,fix,high,?_,
    simultaneous_exact_of_minimal hR S t fm fe tv caps hm he hp hmin⟩
  intro i
  exact minimal_prefix hR S t fm fe tv caps hm he hp hmin n pB b (f i)
    (fun k _ pk=>low k (pk.trans_le (le k))) i le_rfl

end LogicUnity.CrossRepo
