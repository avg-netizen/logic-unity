import LogicUnity.CrossRepo.ImageCoreCofinalLiftPull

/-!
# Two separated intervals of any countable length with signed pullbacks

Append a countable tail to the part of a regular order consisting of
points with countable initial segment. In a countable hull containing
the tail, the part before the tail is an initial segment. Collapse two
such hulls with their images of the tail disjoint. Every finite test
through a point of the second tail pulls back below the corresponding
point of the first, with all tested tail positions specified.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {I : Type v} [LinearOrder I] [WellFoundedLT I] [OrderBot I]
variable {a b c d x y : Ω} {F : Finset Ω} {i j : I} {f g : I → Ω}

structure Interval (f : I → Ω) : Prop where
  strict : StrictMono f
  init : ∀ i, ∀ x, f ⊥ ≤ x → x < f i → ∃ j, f j = x
  small : ∀ i, (Set.Iio (f i)).Countable

structure Shift (f g : I → Ω) : Prop where
  left : Interval f
  right : Interval g
  lt : ∀ i, f i < g ⊥
  pull : ∀ i, ∀ F : Finset Ω, (∀ x ∈ F, x < g i) →
    ∃ h, Copy (f ⊥) F h ∧ (∀ x ∈ F, h x < f i) ∧
      ∀ j, g j ∈ F → h (g j) = f j

namespace Tail

abbrev World (Ω : Type u) [LinearOrder Ω] (I : Type v) :=
  {x : Ω // (Set.Iio x).Countable} ⊕ₗ I

instance wf : WellFoundedLT (World Ω I) :=
  ⟨Sum.lex_wf (wellFounded_lt (α:={x : Ω // (Set.Iio x).Countable})) (wellFounded_lt (α:=I))⟩

def lo (I : Type v) (x : Ω) (h : (Set.Iio x).Countable) : World Ω I :=
  toLex (.inl ⟨x,h⟩)

def hi (Ω : Type u) [LinearOrder Ω] (i : I) : World Ω I := toLex (.inr i)

variable {u w : World Ω I} {B : Set (World Ω I)} {h : World Ω I → Ω}
variable {cx : (Set.Iio x).Countable} {cy : (Set.Iio y).Countable}

omit [WellFoundedLT Ω] [WellFoundedLT I] [OrderBot I] [LinearOrder I] in
theorem split (u : World Ω I) :
    (∃ x, ∃ t : (Set.Iio x).Countable, u = lo I x t) ∨ ∃ i, u = hi Ω i := by
  rcases e : ofLex u with t|i
  · exact .inl ⟨t.1,t.2,congrArg toLex e⟩
  exact .inr ⟨i,congrArg toLex e⟩

omit [WellFoundedLT Ω] [WellFoundedLT I] [OrderBot I] in
theorem ll : lo I x cx < lo I y cy ↔ x < y := Sum.Lex.inl_lt_inl_iff

omit [WellFoundedLT Ω] [WellFoundedLT I] [OrderBot I] in
theorem lh (cx : (Set.Iio x).Countable) (i : I) : lo I x cx < hi Ω i :=
  Sum.Lex.inl_lt_inr _ _

omit [WellFoundedLT Ω] [WellFoundedLT I] [OrderBot I] in
theorem hh : hi Ω i < hi Ω j ↔ i < j := Sum.Lex.inr_lt_inr_iff

omit [WellFoundedLT Ω] [WellFoundedLT I] [OrderBot I] in
theorem count (cx : (Set.Iio x).Countable) : (Set.Iio (lo I x cx)).Countable := by
  classical
  let low (y : Ω) := if e : (Set.Iio y).Countable then lo I y e else lo I x cx
  refine (cx.image low).mono ?_
  intro z i
  rcases split z with ⟨y,j,rfl⟩|⟨m,rfl⟩
  · exact ⟨y,ll.mp i,dif_pos j⟩
  exact ((lh cx m).not_gt i).elim

omit [WellFoundedLT Ω] [WellFoundedLT I] in
theorem below (u : World Ω I) (l : u < hi Ω (⊥ : I)) : (Set.Iio u).Countable := by
  rcases split u with ⟨x,t,rfl⟩|⟨m,rfl⟩
  · exact count t
  exact ((not_lt_of_ge bot_le) (hh.mp l)).elim

omit [WellFoundedLT Ω] [WellFoundedLT I] in
theorem no_max [NoMaxOrder I] (u : World Ω I) : ∃ v, u < v := by
  rcases split u with ⟨x,t,rfl⟩|⟨m,rfl⟩
  · exact ⟨_,lh t (⊥ : I)⟩
  obtain ⟨j,e⟩ := exists_gt m
  exact ⟨_,hh.mpr e⟩

omit [OrderBot I] in
theorem lower_bound (k : Collapse B h) (v : DiagramHull B) (m : lo I x cx ∈ B) :
    x ≤ h (lo I x cx) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra! l
    have t : (Set.Iio (h (lo I x cx))).Countable := cx.mono fun _ j => j.trans l
    have j : lo I _ t < lo I x cx := ll.mpr l
    have y := v.down _ m (count cx) _ j
    exact (k.mono _ y _ m j).not_ge (ih _ l y)

theorem tail_interval (k : Collapse B h) (v : DiagramHull B)
    (sub : ∀ i, hi Ω i ∈ B) : Interval (h ∘ hi Ω) := by
  refine ⟨fun i j e => k.mono _ (sub i) _ (sub j) (hh.mpr e),?_,
    fun i => k.small v (sub i)⟩
  intro i x l t
  obtain ⟨z,m,e⟩ := k.init _ (sub i) _ t
  rcases split z with ⟨y,q,rfl⟩|⟨j,rfl⟩
  · exact (l.not_gt ((k.mono _ m _ (sub ⊥) (lh _ _)).trans_eq' e)).elim
  exact ⟨j,e⟩

omit [OrderBot I] in
theorem extend [Countable I] (v : B.Countable) (cx : (Set.Iio x).Countable) :
    ∃ C : Set (World Ω I), B ⊆ C ∧ lo I x cx ∈ C ∧ (∀ i, hi Ω i ∈ C) ∧ DiagramHull C := by
  let A := B ∪ insert (lo I x cx) (Set.range (hi Ω (I:=I)))
  have c : A.Countable := v.union ((Set.countable_range _).insert _)
  obtain ⟨C,k,j⟩ := exists_diagramHull (lo I x cx) c
  exact ⟨C,fun _ w => k (.inl w),k (.inr (Set.mem_insert _ _)),
    fun i => k (.inr (Set.mem_insert_of_mem _ ⟨i,rfl⟩)),j⟩

end Tail

open Tail

theorem shift_above (reg : Reg Ω) (I : Type v) [LinearOrder I] [WellFoundedLT I]
    [OrderBot I] [NoMaxOrder I] [Countable I] (ca : (Set.Iio a).Countable) :
    ∃ f g : I → Ω, a < f ⊥ ∧ Shift f g := by
  have e : (∅ : Set (World Ω I)).Countable := Set.countable_empty
  obtain ⟨B,_,ia,bs,k⟩ := extend e ca
  obtain ⟨p,u⟩ := k.collapse reg no_max
  let f : I → Ω := p ∘ hi Ω
  have lf := tail_interval u k bs
  obtain ⟨b,bd,cb,_⟩ := exists_bound reg (Set.countable_range f) (by
    rintro _ ⟨i,rfl⟩
    exact lf.small i)
  obtain ⟨C,sub,ib,cs,m⟩ := extend k.count cb
  obtain ⟨q,t⟩ := m.collapse reg no_max
  let g : I → Ω := q ∘ hi Ω
  have rg := tail_interval t m cs
  have af : a < f ⊥ := (lower_bound u k ia).trans_lt (u.mono _ ia _ (bs ⊥) (lh _ _))
  have bg : b < g ⊥ := (lower_bound t m ib).trans_lt (t.mono _ ib _ (cs ⊥) (lh _ _))
  refine ⟨f,g,af,lf,rg,fun i => (bd _ ⟨i,rfl⟩).trans bg,?_⟩
  intro i F low
  obtain ⟨h,d,w,z⟩ := u.pull_below t k sub (bs ⊥) below (bs i) low
  exact ⟨h,d,w,fun j e => z _ (bs j) e⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.shift_above
