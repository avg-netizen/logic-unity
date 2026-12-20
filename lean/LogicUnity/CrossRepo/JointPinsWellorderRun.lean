import LogicUnity.CrossRepo.JointPinsWellorderRoots

/-!
# Finite descents are actual products, with no quotienting of arrows

The set naming the right factor can only grow. A nonempty drop in one
transported block is a finite run of products with that block's root.
The bound on critical points refers to the model itself.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


def RootStep (B : EmbeddingAlgebra α) (r : Finset X → B.A) (b : α)
    (x y : Finset X × B.A) : Prop :=
  y.1 ⊆ x.1 ∧ (∃ t, y.2 = term B (r y.1) t) ∧
    B.crit y.2 < b ∧ x.2 = B.app y.2 (r x.1)

def Escapes (B : EmbeddingAlgebra α) (r : Finset X → B.A) :=
  ∀ b, WellFounded (RootStep B r b)

omit [LinearOrder X] in
theorem spin_run (s : F ⊆ G) (atF : ∃ t, a = term B (r F) t)
    {t : LTerm} (atG : a = term B (r G) t) (n d : ℕ)
    (step : 0 < d) (stop : d ≤ 2^n - evalL n t) :
    Relation.TransGen (RootStep B r (gamma B (r G) n))
      (G,term B (r G) (spin t d)) (F,a) := by
  induction d with
  | zero => exact (lt_irrefl 0 step).elim
  | succ d ih =>
    have l : B.crit (term B (r G) (spin t d)) < gamma B (r G) n :=
      lt_of_not_ge (fun e => Nat.not_succ_le_self d
        (stop.trans ((first_cross B (r G) n t).2 e)))
    rcases Nat.eq_zero_or_pos d with e|e
    · subst d
      exact .single ⟨s,atF,atG.symm ▸ l,by rw [atG];rfl⟩
    have w : RootStep B r (gamma B (r G) n) (G,term B (r G) (spin t (d+1))) (G,term B (r G) (spin t d)) :=
      ⟨Finset.Subset.refl _,⟨spin t d,rfl⟩,l,rfl⟩
    exact Relation.TransGen.head w (ih e (Nat.le_of_succ_le stop))

omit [LinearOrder X] in
theorem run_in_block {i j : ℕ}
    (s : F ⊆ G) (atF : ∃ t, a = term B (r F) t)
    (h : Reading B r (G,i) a b)
    (l : j < i) (same : height B r (G,j) = b) :
    ∃ c, Reading B r (G,j) c b ∧
      Relation.TransGen (RootStep B r b) (G,c) (F,a) := by
  obtain ⟨n,t,e,m,u⟩ := h
  change i = mark n t at e
  change b = gamma B (r G) n at u
  change a = term B (r G) t at m
  rw [u] at same ⊢
  have lev : level j = n := (strict B _).injective same
  have lo := (RealizeDyadicSlots.level_iff j n).mp lev
  have hi : evalL n t ≤ 2^n := (evalL_range n t).2
  let d := i-j
  have stop : d ≤ 2^n - evalL n t := by
    unfold d
    unfold mark at e
    omega
  refine ⟨_,⟨n,spin t d,?_,rfl,rfl⟩,spin_run s atF m n d (Nat.sub_pos_of_lt l) stop⟩
  change j = mark n (spin t d)
  rw [mark,spin_read n t d stop]
  unfold d
  unfold mark at e
  omega

variable (v : Roots B r)
include v

theorem reading_run (h : Reading B r p a b) (l : Less (D:=Dₛ) zₛ q p)
    (same : height B r q = b) :
    ∃ (G : Finset X) (c : B.A), Reading B r (grow (D:=Dₛ) zₛ G q) c b ∧
      Relation.TransGen (RootStep B r b) (G,c) (p.1,a) ∧
      (grow (D:=Dₛ) zₛ G q).1 = G := by
  let K := q.1 ∪ p.1
  have u : p.1 ⊆ K := Finset.subset_union_right
  have g : (grow (D:=Dₛ) zₛ K p).1 = K := by
    rw [support,Finset.union_eq_left.mpr u]
  have f : (grow (D:=Dₛ) zₛ K q).1 = K := by
    rw [support,Finset.union_eq_left.mpr (show q.1 ⊆ K from Finset.subset_union_left)]
  have pEq : (K,(grow (D:=Dₛ) zₛ K p).2) = grow (D:=Dₛ) zₛ K p := Prod.ext g.symm rfl
  have qEq : (K,(grow (D:=Dₛ) zₛ K q).2) = grow (D:=Dₛ) zₛ K q := Prod.ext f.symm rfl
  have atF : ∃ t, a = term B (r p.1) t := by
    obtain ⟨_,t,_,e,_⟩ := h
    exact ⟨_,e⟩
  have aK := Reading.grow L v h K
  have m := (height_grow L v q K).trans same
  rw [←pEq] at aK
  rw [←qEq] at m
  obtain ⟨c,t,w⟩ := run_in_block u atF aK ((common _ (F:=K)
    Finset.subset_union_left u).mp l) m
  exact ⟨K,c,qEq ▸ t,w,f⟩

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.spin_run
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.reading_run
