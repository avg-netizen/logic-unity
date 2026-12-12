import LogicUnity.CrossRepo.AnchorCaps
import LogicUnity.CrossRepo.GlobalMove
import LogicUnity.CrossRepo.FirstTarget
import Proofs.N61.RespectContinuity

/-! Shrink an arbitrary prefix below a positive limit of unbounded
sources while preserving unboundedness and every later unbounded atom. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {R : Rows} {a b z : O}

/-- The predicate on the reassignment keeps unbounded sources above the
cut fixed. Earlier unbounded sources remain unbounded below the new limit. -/
def Compresses (R : Rows) (a z x y : O) : Prop :=
  (x<a → y<z) ∧ (x∈unboundedRowOne R → y∈unboundedRowOne R ∧ (a≤x → y=x))

theorem compress_caps_at_limit (hR : presents (· ≤ 1) true R) (a : O)
    (zp : 0<z) (cof : ∀ p<z, ∃ y<z, p<y ∧ y∈unboundedRowOne R)
    {ι : Type*} [LinearOrder ι] [Fintype ι] (f : ι→O) (S : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i) (tv : ∀ i∈S,(t i).Valid f)
    (caps : ∀ i∈S,RowOneExactCap R (f i) ((t i).val f)) :
    ∃ g : ι→O, StrictMono g ∧ (∀ i,(ω:O)^g i=g i) ∧ g≤f ∧
      (∀ i,Compresses R a z (f i) (g i)) ∧
      ∀ i∈S,RowOneExactCap R (g i) ((t i).val g) := by
  let D : Set (ι→O) := {h | StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧ h≤f ∧
    (∀ i,f i∈unboundedRowOne R → h i∈unboundedRowOne R ∧ (a≤f i → h i=f i)) ∧
    (∀ i∈S,R 1 (h i) ((t i).val h))}
  have init : f∈D := ⟨fm,fe,le_rfl,fun _ u=>⟨u,fun _=>rfl⟩,fun i hi=>
    ((caps i hi).2 _ (caps i hi).1).mpr le_rfl⟩
  haveI : WellFoundedLT (ι→O) := WellQuasiOrderedLE.to_wellFoundedLT
  obtain ⟨g,⟨gm,ge,gf,keep,pos⟩,least⟩ := wellFounded_lt.has_min D ⟨f,init⟩
  refine ⟨g,gm,ge,gf,fun i=>⟨?_,keep i⟩,?_⟩
  · intro ia
    by_contra! bad
    let A := Finset.univ.filter (fun k=>z≤g k)
    have ai : i∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩
    let j := A.min' ⟨i,ai⟩
    have zj : z≤g j := (Finset.mem_filter.mp (A.min'_mem ⟨i,ai⟩)).2
    have ja : f j<a := (fm.monotone (A.min'_le _ ai)).trans_lt ia
    let T := Finset.univ.filter (fun k=>k<j)
    have small : T.sup g<z := (Finset.sup_lt_iff zp).mpr (fun k hk=>
      lt_of_not_ge (fun geq=>(Finset.mem_filter.mp hk).2.not_ge
        (A.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,geq⟩))))
    obtain ⟨y,yz,lo,uy⟩ := cof _ small
    have ye : (ω:O)^y=y := unbounded_subset_all_levels hR uy 0
    obtain ⟨h,hm,he,hp,hg,_,_,hj,off⟩ :=
      lower_one hR S t fm fe tv caps gm ge pos j lo ye (yz.le.trans zj)
        (fun k kj=>(Finset.le_sup (f:=g) (show k∈T from Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,kj⟩)).trans_lt lo)
    apply least h _ ⟨hg,fun le=>(hj.trans_lt (yz.trans_le zj)).not_ge (le j)⟩
    refine ⟨hm,he,hg.trans gf,?_,?_⟩
    · intro k uk
      by_cases eq : k=j
      · subst k
        rw [hj]
        exact ⟨uy,fun aj=>(ja.not_ge aj).elim⟩
      rw [off _ eq]
      exact keep k uk
    · intro k ks
      by_cases eq : k=j
      · subst k
        have comp := EpsTerm.lt_transport fm hm fe he (tv j ks)
          (show (EpsTerm.eps j).Valid f from trivial) (EpsTerm.transfer_valid fm hm fe he _ (tv j ks))
          (show (EpsTerm.eps j).Valid h from trivial)
        have reach : h j∈unboundedRowOne R := hj.symm ▸ uy
        exact reach _ (le_of_not_gt (comp.not.mp (caps j ks).1.not_gt))
      exact hp k (Finset.mem_erase.mpr ⟨eq,ks⟩)
  · apply exact_of_fixed_unbounded hR S t fm fe tv caps gm ge pos
    intro k km ke kp fix kg
    exact least k ⟨km,ke,kg.le.trans gf,fun i hi=>by rw [fix i hi]; exact keep i hi,kp⟩ kg

/-- A simultaneous downward move on any finite one-row sample. -/
theorem compress_epsilon_at_limit (hR : presents (· ≤ 1) true R) (a : O)
    (zp : 0<z) (cof : ∀ p<z, ∃ y<z, p<y ∧ y∈unboundedRowOne R) (F : Finset O) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω:O)^g i=g i) ∧
      (∀ i, Compresses R a z i.val.val (g i)) ∧ (∀ i, g i ≤ i.val.val) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω:O)^x=x →
        (R 1 x y ↔ R 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  apply epsilon_move_of_placement hR F (Compresses R a z)
  intro ι _ _ f S U t fm fe tv caps ub pos
  obtain ⟨g,gm,ge,gf,K,A⟩ := compress_caps_at_limit hR a zp cof f S t fm fe
    (fun i hi=>tv i (Finset.mem_union_left _ hi)) caps
  refine ⟨g,gm,ge,K,gf,?_,A⟩
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact ((A i h).2 _ (A i h).1).mpr le_rfl
  · have hu := Finset.mem_union_right S h
    have cmp := EpsTerm.lt_transport fm gm fe ge (tv i hu)
      (show (EpsTerm.eps i).Valid f from trivial) (EpsTerm.transfer_valid fm gm fe ge _ (tv i hu))
      (show (EpsTerm.eps i).Valid g from trivial)
    exact ((K i).2 (ub i h)).1 _ (le_of_not_gt
      (cmp.not.mp (presented_row_le hR le_rfl (pos i hu)).not_gt))

theorem first_pair_unique_through_target (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) (x y : O) (xy : x<y) (yb : y≤b) :
    R 2 x y ↔ x=a ∧ y=b := by
  refine ⟨fun edge=>?_,fun e=>by rw [e.1,e.2]; exact P.2.1⟩
  obtain ⟨ax,by'⟩ := P.2.2 _ _ xy edge
  have eq := yb.antisymm by'
  subst y
  refine ⟨?_,rfl⟩
  have hit := presented_row_down hR (by decide : 1≤2) le_rfl (by decide) edge
  have smaller := row_respects_previous hR (k:=1) (by decide) le_rfl ax P.2.1 hit
  exact (ax.eq_or_lt.resolve_right (fun lt=>xy.not_ge (P.2.2 _ _ lt smaller).2)).symm

theorem compress_first_pair (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) (F : Finset O) :
    ∃ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
      StrictMono g ∧ (∀ i, (ω : O)^g i = g i) ∧ (∀ i, g i ≤ i.val.val) ∧
      (∀ i, i.val.val < a → g i < firstIncomingLimit) ∧
      (∀ x ∈ F, (EpsTerm.code x).support ⊆ E) ∧
      moveByEpsilon E g a = a ∧ moveByEpsilon E g b = b ∧
      (∀ x ∈ F, ∀ y ∈ F, (ω:O)^x=x →
        (Q 1 x y ↔ Q 1 (moveByEpsilon E g x) (moveByEpsilon E g y))) := by
  have cof (p : O) (hp : p<firstIncomingLimit) :
      ∃ y<firstIncomingLimit, p<y ∧ y∈unboundedRowOne Q := by
    rw [←iv6_all_levels_eq_unbounded hQ]
    exact intersection_cofinal_below_firstIncomingLimit p hp
  obtain ⟨E,g,gm,ge,K,gf,S,H⟩ := compress_epsilon_at_limit hQ a
    (epsilon_pos firstIncomingLimit_least.1.1) cof (insert a (insert b F))
  have fixed (x : O) (mem : x∈insert a (insert b F)) (ax : a≤x) (hx : x∈allEpsLevels Q) :
      moveByEpsilon E g x=x := by
    let u : EpsilonAtom := ⟨x,hx 0⟩
    have h : u∈E := by
      apply S x mem
      rw [show x=u.val from rfl,EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    let i : {i : EpsilonAtom // i∈E} := ⟨u,h⟩
    rw [iv6_all_levels_eq_unbounded hQ] at hx
    exact (moveByEpsilon_atom i).trans (((K i).2 hx).2 ax)
  exact ⟨E,g,gm,ge,gf,fun i=>(K i).1,fun x hx=>S x (by simp [hx]),
    fixed a (by simp) le_rfl (first_additive_source_in_intersection hR P),
    fixed b (by simp) P.1.le (first_additive_target_in_intersection hR P),
    fun x hx y hy=>H x (by simp [hx]) y (by simp [hy])⟩
end LogicUnity.CrossRepo
