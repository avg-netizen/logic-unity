import LogicUnity.CrossRepo.ImageCoreCofinalLiftDenseRoof

/-!
# Realizing the six-point test above and below the positive core

The larger construction uses two hulls containing the cut and
two points above it. The second point bounds the entire pullback,
so the resulting row has a nonempty gap. Collapsing again at the
first uncountable cut makes the head of this row a roof of another.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


namespace SetHull

private abbrev Base := Ordinal.{0}

section
variable {Λ : Type 1} [LinearOrder Λ] [WellFoundedLT Λ]
variable {B C : Set Λ} {f g : Λ → Base} {p q : Λ}

theorem long_row (k : Collapse B f) (m : Collapse C g) (v : SetHull B)
    (bc : B ⊆ C) (i : p ∈ B) (s : ∀ x < p, _root_.Small.{0} (Set.Iio x))
    (j : q ∈ B) (u : p < q) (l : f p < g p) : Fact [f p,g p,g q] 1 := by
  refine (triple_iff l (m.mono _ (bc i) _ (bc j) u)).mpr ?_
  intro F e low
  have sub (a) (t : a ∈ insert (g q) F) : ∃ x ∈ C, g x = a := by
    rcases Finset.mem_insert.mp t with w|w
    exacts [⟨q,bc j,w.symm⟩,m.init _ (bc j) _ (low _ w)]
  obtain ⟨h,b,r⟩ := pull k m v bc i s sub
  have z := Finset.mem_insert_self (g q) F
  exact ⟨_,posCopy_of_copy (copy_mono_subset b (Finset.subset_insert _ _)),
    r _ i (Finset.mem_insert_of_mem e),fun _ t =>
      ((b.1 _ (Finset.mem_insert_of_mem t) _ z (low _ t)).trans_eq (r _ j z)).trans_le
        (k.le m bc j)⟩

end

private abbrev OrderSpace := Base ⊕ₗ ℕ

private local instance orderSpaceWF : WellFoundedLT OrderSpace :=
  ⟨Sum.lex_wf (wellFounded_lt (α:=Base)) (wellFounded_lt (α:=ℕ))⟩

private def first (x : Base) : OrderSpace := toLex (.inl x)
private def mark (i : ℕ) : OrderSpace := toLex (.inr i)

private theorem first_lt {x y : Base} : first x < first y ↔ x < y := Sum.Lex.inl_lt_inl_iff
private theorem before_mark (x : Base) (i : ℕ) : first x < mark i := Sum.Lex.inl_lt_inr _ _

private theorem higher (x : OrderSpace) : ∃ y, x < y := by
  rcases x with (x|i)
  · exact ⟨_,before_mark _ 0⟩
  exact ⟨mark (i+1),Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self _)⟩

private theorem lower_small (x : OrderSpace) (u : x < mark 0) :
    _root_.Small.{0} (Set.Iio x) := by
  rcases x with (a|i)
  · refine small_subset (s:=first '' Set.Iio a) ?_
    rintro (y|n) h
    · exact ⟨y,first_lt.mp h,rfl⟩
    exact ((before_mark a n).not_gt h).elim
  exact (Nat.not_lt_zero i (Sum.Lex.inr_lt_inr_iff.mp u)).elim

private theorem first_le {B : Set OrderSpace} {f : OrderSpace → Base} {a : Base}
    (k : Collapse B f) (v : SetHull B) (i : first a ∈ B) : a ≤ f (first a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_contra! l
    have e := first_lt.mpr l
    have j := v.down _ i (lower_small _ (before_mark a 0)) _ e
    exact (k.mono _ j _ i e).not_ge (ih _ l j)

theorem above_gap (a : Ordinal.{0}) :
    ∃ x y z t : Ordinal.{0}, a < x ∧ Fact [x,y,z] 1 ∧ y < t ∧ t < z := by
  let A : Set OrderSpace := {mark 0,mark 1,mark 2,first a}
  obtain ⟨B,sub,v⟩ := exists_above (A:=A) (mark 0) (by unfold A; infer_instance)
  have i := sub (show mark 0 ∈ A by simp [A])
  have j := sub (show mark 2 ∈ A by simp [A])
  have s := sub (show mark 1 ∈ A by simp [A])
  have ia := sub (show first a ∈ A by simp [A])
  obtain ⟨f,k⟩ := v.collapse higher
  have l := (first_le k v ia).trans_lt (k.mono _ ia _ i (before_mark _ 0))
  have miss : first (f (mark 0)) ∉ B := fun e =>
    (k.mono _ e _ i (before_mark _ 0)).not_ge (first_le k v e)
  haveI := v.small
  obtain ⟨C,m,w⟩ := exists_above (A:=insert (first (f (mark 0))) B) (mark 0) (by infer_instance)
  have bc : B ⊆ C := (Set.subset_insert _ _).trans m
  obtain ⟨g,d⟩ := w.collapse higher
  have e := moved k d v bc i lower_small (m (Set.mem_insert _ _)) (before_mark _ 0) miss
  have u : mark 0 < mark 1 := Sum.Lex.inr_lt_inr_iff.mpr (by decide)
  have t : mark 1 < mark 2 := Sum.Lex.inr_lt_inr_iff.mpr (by decide)
  exact ⟨_,_,_,_,l,long_row k d v bc i lower_small j (u.trans t) e,
    d.mono _ (bc i) _ (bc s) u,d.mono _ (bc s) _ (bc j) t⟩

end SetHull

variable (reg : Reg Ω)

include reg in
theorem dense_roof (ca : (Set.Iio a).Countable) :
    ∃ r s : Ω, a < r ∧ DenseRoof r s := by
  obtain ⟨p,k⟩ : ∃ p : Ordinal.{0}, UncountableCut p := ⟨_,uncountable_ordinal⟩
  obtain ⟨x,y,z,t,l,h,u,w⟩ := SetHull.above_gap p
  let A : Set Ordinal.{0} := {x,y,z,t}
  obtain ⟨C,g,r,sub,_,_,m,b,_,v⟩ :=
    k.roofs (A:=A) reg (reg_nomax reg_ordinal) (by simp [A]) ca
  have ix : x ∈ A := by simp [A]
  have iy : y ∈ A := by simp [A]
  have iz : z ∈ A := by simp [A]
  have it : t ∈ A := by simp [A]
  exact ⟨r,g p,b,g x,g y,g z,g t,v _ ix l,
    (m.facts [x,y,z] 1 (by simp [sub ix,sub iy,sub iz])).mp h,
    m.mono _ (sub iy) _ (sub it) u,m.mono _ (sub it) _ (sub iz) w⟩

local notation "D" => leastPosCoreI reg

theorem dense_roof_below (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ x y, Inside F b D x ∧ Inside F b D y ∧ DenseRoof x y := by
  obtain ⟨x,y,l,t⟩ := dense_roof reg (Iio_leastPosCoreI_countable reg)
  obtain ⟨G,i,j,u,v⟩ := t.test (d:=D)
  obtain ⟨f,k,q,m⟩ := screened_positive reg low (fun _ i => l.le.trans (u _ i)) bd
  exact ⟨f x,f y,⟨(q _ i).1,(q _ i).2,m _ i⟩,⟨(q _ j).1,(q _ j).2,m _ j⟩,v _ k⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SetHull.long_row
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SetHull.above_gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.dense_roof
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.dense_roof_below

