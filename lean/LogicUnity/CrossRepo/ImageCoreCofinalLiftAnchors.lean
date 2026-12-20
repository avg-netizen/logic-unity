import LogicUnity.CrossRepo.ImageCoreCofinalLiftRows

/-!
# Cofinal shifted intervals based at signed core points

The first interval can be held fixed while the second is chosen
arbitrarily high in the countable part. Its base therefore receives
all finite signed diagrams. The construction iterates, giving a
sequence of core points with exact pullbacks between any two of them.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open Tail

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {I : Type v} [LinearOrder I] [OrderBot I]
variable {a b c d x y : Ω} {F : Finset Ω} {i j : I} {f g h : I → Ω}

theorem Shift.trans (k : Shift f g) (t : Shift g h) : Shift f h := by
  refine ⟨k.left,t.right,fun i => (k.lt i).trans (t.lt _),?_⟩
  intro i F low
  obtain ⟨u,p,l,v⟩ := t.pull _ _ low
  have bound (x) (j : x ∈ F.image u) : x < g i := by
    obtain ⟨a,w,rfl⟩ := Finset.mem_image.mp j
    exact l _ w
  obtain ⟨r,s,w,e⟩ := k.pull _ _ bound
  have sub (x) (j : x ∈ F) := Finset.mem_image_of_mem u j
  have p' : Copy (f ⊥) F u :=
    ⟨p.1,fun _ j l => p.2.1 _ j (l.trans (k.lt _)),p.2.2⟩
  refine ⟨r ∘ u,p'.comp sub s,fun _ j => w _ (sub _ j),?_⟩
  intro j t
  have m := sub _ t
  rw [Function.comp_apply,v _ t]
  rw [v _ t] at m
  exact e _ m

variable [WellFoundedLT I]

/-- An interval obtained by collapsing a countable hull of the full tail. -/
def Anchor (f : I → Ω) :=
  ∃ (B : Set (World Ω I)) (p : World Ω I → Ω),
    DiagramHull B ∧ (∀ i, hi Ω i ∈ B) ∧ Collapse B p ∧ f = p ∘ hi Ω

omit [OrderBot I] in
theorem Anchor.small (v : Anchor f) (i : I) : (Set.Iio (f i)).Countable := by
  obtain ⟨_,_,k,u,w,rfl⟩ := v
  exact w.small k (u i)

theorem Anchor.interval (v : Anchor f) : Interval f := by
  obtain ⟨_,_,k,u,w,rfl⟩ := v
  exact tail_interval w k u

variable (reg : Reg Ω)
include reg

theorem anchor_above (I : Type v) [LinearOrder I] [WellFoundedLT I]
    [OrderBot I] [NoMaxOrder I] [Countable I] (ca : (Set.Iio a).Countable) :
    ∃ f : I → Ω, a < f ⊥ ∧ Anchor f := by
  have e : (∅ : Set (World Ω I)).Countable := Set.countable_empty
  obtain ⟨B,_,ia,bs,k⟩ := extend e ca
  obtain ⟨p,u⟩ := k.collapse reg no_max
  exact ⟨_,(lower_bound u k ia).trans_lt (u.mono _ ia _ (bs ⊥) (lh _ _)),B,p,k,bs,u,rfl⟩

variable [NoMaxOrder I] [Countable I]

theorem Anchor.higher (v : Anchor f) (cb : (Set.Iio b).Countable) :
    ∃ g : I → Ω, b < g ⊥ ∧ Anchor g ∧ Shift f g := by
  obtain ⟨B,p,k,bs,u,rfl⟩ := v
  let f := p ∘ hi Ω (I:=I)
  have lf := tail_interval u k bs
  have small (x) (i : x ∈ insert b (Set.range f)) : (Set.Iio x).Countable := by
    rcases i with e|⟨j,rfl⟩
    · rwa [e]
    exact lf.small j
  obtain ⟨c,bd,cc,_⟩ := exists_bound reg ((Set.countable_range f).insert b) small
  obtain ⟨C,sub,ic,cs,m⟩ := extend k.count cc
  obtain ⟨q,t⟩ := m.collapse reg no_max
  let g := q ∘ hi Ω (I:=I)
  have cg : c < g ⊥ := (lower_bound t m ic).trans_lt (t.mono _ ic _ (cs ⊥) (lh _ _))
  refine ⟨g,(bd _ (Set.mem_insert _ _)).trans cg,⟨C,q,m,cs,t,rfl⟩,lf,tail_interval t m cs,
    fun i => (bd _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩)).trans cg,?_⟩
  intro i F low
  obtain ⟨h,d,w,z⟩ := u.pull_below t k sub (bs ⊥) below (bs i) low
  exact ⟨h,d,w,fun j e => z _ (bs j) e⟩

theorem Anchor.core (v : Anchor f) : CoreI (f ⊥) := by
  intro F
  obtain ⟨h,w,t⟩ := ImageCore.reflect reg (v.small ⊥) F
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem h i
  have sm (x) (i : x ∈ (F.image h : Set Ω)) : (Set.Iio x).Countable := by
    obtain ⟨a,j,rfl⟩ := Finset.mem_image.mp i
    exact t _ j
  obtain ⟨b,l,cb,_⟩ := exists_bound reg (F.image h).countable_toSet sm
  obtain ⟨g,d,_,k⟩ := v.higher reg cb
  obtain ⟨m,q,r,_⟩ := k.pull ⊥ (F.image h) (fun _ i => (l _ i).trans d)
  exact ⟨m ∘ h,w.comp sub q,fun _ i => r _ (sub _ i)⟩

theorem Anchor.cofinal (v : Anchor f) (cb : (Set.Iio b).Countable) :
    ∃ g : I → Ω, b < g ⊥ ∧ CoreI (g ⊥) ∧ Shift f g := by
  obtain ⟨g,t,u,k⟩ := v.higher reg cb
  exact ⟨g,t,u.core reg,k⟩

theorem Anchor.sequence (v : Anchor f) :
    ∃ p : ℕ → I → Ω, p 0 = f ∧ (∀ n, CoreI (p n ⊥)) ∧
      ∀ m n, m < n → Shift (p m) (p n) := by
  let X := {g : I → Ω // Anchor g}
  have step (g : X) : ∃ h : X, Shift g.1 h.1 := by
    obtain ⟨h,_,k,t⟩ := g.2.higher reg (g.2.small ⊥)
    exact ⟨⟨h,k⟩,t⟩
  choose s e using step
  let p (n : ℕ) : X := s^[n] ⟨f,v⟩
  have next (n : ℕ) : Shift (p n).1 (p (n+1)).1 := by
    simp only [p,Function.iterate_succ_apply']
    exact e _
  refine ⟨fun n => (p n).1,rfl,fun n => (p n).2.core reg,?_⟩
  intro m n mn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (Nat.lt_succ_iff.mp mn).lt_or_eq with t|t
    · exact (ih t).trans (next _)
    rw [t]
    exact next _

theorem shifted_cores (I : Type v) [LinearOrder I] [WellFoundedLT I]
    [OrderBot I] [NoMaxOrder I] [Countable I] (ca : (Set.Iio a).Countable) :
    ∃ p : ℕ → I → Ω, a < p 0 ⊥ ∧ (∀ n, CoreI (p n ⊥)) ∧
      ∀ m n, m < n → Shift (p m) (p n) := by
  obtain ⟨f,h,k⟩ := anchor_above reg I ca
  obtain ⟨p,e,w,t⟩ := k.sequence reg
  exact ⟨p,by rwa [e],w,t⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Shift.trans
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Anchor.core
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Anchor.cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.shifted_cores
