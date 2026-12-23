import LogicUnity.CrossRepo.DotRecoverFullBlocks
namespace LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral

variable {ι : Type} {T : ι→Type}

/-- The type block partition needs only mutual cofinality and
coinitiality, not a primary coordinate for every type. In
particular a fully anchored (zero-field) type can be a singleton. -/
structure System (T : ι→Type) where
  inhabit : ∀ i, Nonempty (T i)
  lt : Sigma T → Sigma T → Prop
  irrefl : ∀ x, ¬lt x x
  trans : ∀ {x y z},lt x y→lt y z→lt x z
  total : ∀ {x y},x≠y→lt x y∨lt y x

namespace System
variable (S : System T)

def Before (i j : ι) : Prop := ∀ a : T i,∀ b : T j,S.lt ⟨i,a⟩ ⟨j,b⟩

def Cofinal (i j : ι) : Prop := ∀ a : T i,∃ b : T j,¬S.lt ⟨j,b⟩ ⟨i,a⟩

def Coinitial (i j : ι) : Prop := ∀ a : T i,∃ b : T j,¬S.lt ⟨i,a⟩ ⟨j,b⟩

def Inter (i j : ι) : Prop :=
  S.Cofinal i j ∧ S.Cofinal j i ∧ S.Coinitial i j ∧ S.Coinitial j i

theorem neg_trans {x y z : Sigma T} (A : ¬S.lt y x) (B : ¬S.lt z y) :
    ¬S.lt z x := by
  intro H
  rcases eq_or_ne x y with rfl|N
  · exact B H
  · rcases S.total N with D|D
    · exact B (S.trans H D)
    · exact A D

theorem coinitial_trans {i j k : ι} (H : S.Coinitial i j) (K : S.Coinitial j k) :
    S.Coinitial i k := by
  intro a
  obtain ⟨b,B⟩ := H a
  obtain ⟨c,C⟩ := K b
  exact ⟨c,S.neg_trans C B⟩

theorem cofinal_trans {i j k : ι} (H : S.Cofinal i j) (K : S.Cofinal j k) :
    S.Cofinal i k := by
  intro a
  obtain ⟨b,B⟩ := H a
  obtain ⟨c,C⟩ := K b
  exact ⟨c,S.neg_trans B C⟩

theorem inter_refl (i : ι) : S.Inter i i := by
  have R : ∀ a : T i,∃ b : T i,¬S.lt ⟨i,a⟩ ⟨i,b⟩ := fun a=>⟨a,S.irrefl _⟩
  exact ⟨fun a=>⟨a,S.irrefl _⟩,fun a=>⟨a,S.irrefl _⟩,R,R⟩

theorem inter_symm {i j : ι} (H : S.Inter i j) : S.Inter j i :=
  ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩

theorem inter_trans {i j k : ι} (H : S.Inter i j) (K : S.Inter j k) :
    S.Inter i k :=
  ⟨S.cofinal_trans H.1 K.1,S.cofinal_trans K.2.1 H.2.1,
    S.coinitial_trans H.2.2.1 K.2.2.1,S.coinitial_trans K.2.2.2 H.2.2.2⟩

theorem before_irrefl (i : ι) : ¬S.Before i i := by
  intro H
  obtain ⟨a⟩ := S.inhabit i
  exact S.irrefl _ (H a a)

theorem before_trans {i j k : ι} (H : S.Before i j) (K : S.Before j k) :
    S.Before i k := by
  intro a c
  obtain ⟨b⟩ := S.inhabit j
  exact S.trans (H a b) (K b c)

theorem before_not_inter {i j : ι} (H : S.Before i j) : ¬S.Inter i j := by
  intro I
  obtain ⟨b⟩ := S.inhabit j
  obtain ⟨a,A⟩ := I.2.1 b
  exact A (H a b)

theorem before_left {i i' j : ι} (H : S.Inter i i') (K : S.Before i j) :
    S.Before i' j := by
  intro a b
  obtain ⟨c,C⟩ := H.2.1 a
  rcases eq_or_ne (⟨i',a⟩ : Sigma T) ⟨i,c⟩ with E|N
  · rw [E];exact K c b
  · exact S.trans ((S.total N).resolve_right C) (K c b)

theorem before_right {i j j' : ι} (H : S.Inter j j') (K : S.Before i j) :
    S.Before i j' := by
  intro a b
  obtain ⟨c,C⟩ := H.2.2.2 b
  rcases eq_or_ne (⟨j,c⟩ : Sigma T) ⟨j',b⟩ with E|N
  · rw [←E];exact K a c
  · exact S.trans (K a c) ((S.total N).resolve_right C)

theorem before_congr {i j i' j' : ι} (H : S.Inter i i') (K : S.Inter j j') :
    S.Before i j↔S.Before i' j' :=
  ⟨fun M=>S.before_right K (S.before_left H M),
   fun M=>S.before_right (S.inter_symm K) (S.before_left (S.inter_symm H) M)⟩

variable [Fintype ι] [DecidableEq ι]
noncomputable def tag (i : ι) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j=>S.Before j i)).card

theorem tag_inter {i j : ι} (H : S.Inter i j) : S.tag i=S.tag j := by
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

variable (Hclass : ∀ i j,S.Before i j∨S.Before j i∨S.Inter i j)
include Hclass in
theorem tag_eq_iff (i j : ι) : S.tag i=S.tag j↔S.Inter i j := by
  constructor
  · intro E
    rcases Hclass i j with H|H|H
    · exact ((S.tag_before H).ne E).elim
    · exact ((S.tag_before H).ne E.symm).elim
    · exact H
  · exact S.tag_inter

include Hclass in
theorem tag_lt_iff (i j : ι) : S.tag i<S.tag j↔S.Before i j := by
  constructor
  · intro L
    rcases Hclass i j with H|H|H
    · exact H
    · exact (L.not_gt (S.tag_before H)).elim
    · exact (L.ne (S.tag_inter H)).elim
  · exact S.tag_before

#print axioms inter_trans
#print axioms before_congr
#print axioms tag_eq_iff
#print axioms tag_lt_iff
end System
end LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral
