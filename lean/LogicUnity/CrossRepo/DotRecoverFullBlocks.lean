import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

namespace LogicUnity.CrossRepo.DotRecoverFullBlocks
variable {ι : Type} {T : ι→Type}

/-- A family of orbit types with a primary coordinate for each
type, already compared by the two-type cut classifier. -/
structure System (T : ι→Type) where
  key : ∀ i,T i→ℚ
  onto : ∀ i,Function.Surjective (key i)
  lt : (Sigma T)→(Sigma T)→Prop
  irrefl : ∀ x,¬lt x x
  trans : ∀ {x y z},lt x y→lt y z→lt x z
  within : ∀ i (a b : T i),key i a<key i b→lt ⟨i,a⟩ ⟨i,b⟩
  classify : ∀ i j,
    (∀ a : T i,∀ b : T j,lt ⟨i,a⟩ ⟨j,b⟩) ∨
    (∀ a : T i,∀ b : T j,lt ⟨j,b⟩ ⟨i,a⟩) ∨
    (∀ a : T i,∀ b : T j,
      (key i a<key j b→lt ⟨i,a⟩ ⟨j,b⟩) ∧
      (key j b<key i a→lt ⟨j,b⟩ ⟨i,a⟩))

namespace System
variable (S : System T)
-- Different types can be globally separated or share their primary coordinate.
def Before (i j : ι) : Prop := ∀ a : T i,∀ b : T j,S.lt ⟨i,a⟩ ⟨j,b⟩

def Interwoven (i j : ι) : Prop := ∀ a : T i,∀ b : T j,
    (S.key i a<S.key j b→S.lt ⟨i,a⟩ ⟨j,b⟩) ∧
    (S.key j b<S.key i a→S.lt ⟨j,b⟩ ⟨i,a⟩)

theorem inter_refl (i : ι) : S.Interwoven i i :=
  fun a b=>⟨S.within i a b,S.within i b a⟩

theorem inter_symm {i j : ι} (H : S.Interwoven i j) : S.Interwoven j i :=
  fun a b=>(H b a).symm

theorem inter_trans {i j k : ι} (H : S.Interwoven i j) (K : S.Interwoven j k) :
    S.Interwoven i k := by
  intro a c
  constructor
  · intro L
    obtain ⟨b,E⟩ := S.onto j ((S.key i a+S.key k c)/2)
    exact S.trans ((H a b).1 (by rw [E];linarith)) ((K b c).1 (by rw [E];linarith))
  · intro L
    obtain ⟨b,E⟩ := S.onto j ((S.key i a+S.key k c)/2)
    exact S.trans ((K b c).2 (by rw [E];linarith)) ((H a b).2 (by rw [E];linarith))

theorem before_irrefl (i : ι) : ¬S.Before i i := by
  intro H
  obtain ⟨a,_⟩ := S.onto i 0
  exact S.irrefl _ (H a a)

theorem before_trans {i j k : ι} (H : S.Before i j) (K : S.Before j k) :
    S.Before i k := by
  intro a c
  obtain ⟨b,_⟩ := S.onto j 0
  exact S.trans (H a b) (K b c)

theorem before_asymm {i j : ι} (H : S.Before i j) : ¬S.Before j i :=
  fun K=>S.before_irrefl i (S.before_trans H K)

theorem before_not_inter {i j : ι} (H : S.Before i j) : ¬S.Interwoven i j := by
  intro K
  obtain ⟨a,A⟩ := S.onto i 1
  obtain ⟨b,B⟩ := S.onto j 0
  exact S.irrefl _ (S.trans (H a b) ((K a b).2 (by rw [A,B];linarith)))

theorem before_left {i i' j : ι} (H : S.Interwoven i i') (K : S.Before i j) :
    S.Before i' j := by
  intro a b
  obtain ⟨c,E⟩ := S.onto i (S.key i' a+1)
  exact S.trans ((H c a).2 (by rw [E];linarith)) (K c b)

theorem before_right {i j j' : ι} (H : S.Interwoven j j') (K : S.Before i j) :
    S.Before i j' := by
  intro a b
  obtain ⟨c,E⟩ := S.onto j (S.key j' b-1)
  exact S.trans (K a c) ((H c b).1 (by rw [E];linarith))

theorem before_congr {i j i' j' : ι} (H : S.Interwoven i i') (K : S.Interwoven j j') :
    S.Before i j↔S.Before i' j' :=
  ⟨fun M=>S.before_right K (S.before_left H M),
   fun M=>S.before_right (S.inter_symm K) (S.before_left (S.inter_symm H) M)⟩

variable [Fintype ι] [DecidableEq ι]
noncomputable def tag (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j=>S.Before j i)).card

theorem tag_inter {i j : ι} (H : S.Interwoven i j) : S.tag i=S.tag j := by
  classical
  unfold tag
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact S.before_congr (S.inter_refl k) H

theorem tag_before {i j : ι} (H : S.Before i j) : S.tag i<S.tag j := by
  classical
  unfold tag
  apply Finset.card_lt_card
  have Sub : Finset.univ.filter (fun k=>S.Before k i)⊆Finset.univ.filter (fun k=>S.Before k j) := by
    intro k K
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at K ⊢
    exact S.before_trans K H
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Sub,?_⟩
  intro E
  have M : i∈Finset.univ.filter (fun k=>S.Before k j) := by simp [H]
  rw [←E] at M
  exact S.before_irrefl i ((Finset.mem_filter.mp M).2)

/-- The interwoven classes form a finite, linearly ordered block
system. Numeric tags faithfully encode the blocks for arbitrary
finite families, not just pairs. -/
theorem tag_eq_iff (i j : ι) : S.tag i=S.tag j↔S.Interwoven i j := by
  constructor
  · intro E
    rcases S.classify i j with H|H|H
    · exact ((S.tag_before H).ne E).elim
    · exact ((S.tag_before (fun b a=>H a b)).ne E.symm).elim
    · exact H
  · exact S.tag_inter

theorem tag_lt_iff (i j : ι) : S.tag i<S.tag j↔S.Before i j := by
  constructor
  · intro L
    rcases S.classify i j with H|H|H
    · exact H
    · exact (L.not_gt (S.tag_before (fun b a=>H a b))).elim
    · exact (L.ne (S.tag_inter H)).elim
  · exact S.tag_before

#print axioms inter_trans
#print axioms before_congr
#print axioms tag_eq_iff
#print axioms tag_lt_iff
end System
end LogicUnity.CrossRepo.DotRecoverFullBlocks
