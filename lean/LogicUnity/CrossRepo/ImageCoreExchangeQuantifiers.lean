import LogicUnity.CrossRepo.ImageCoreExchangeWindows

/-!
# The two quantifiers for challenges and replies

An uncovered choice would distinguish two overlapping windows.
Make that choice on the longer window and compare two such choices.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows

open Filter
universe u v
variable {α : Type u} {β : Type v} {n r : ℕ} {P : List ℕ → Prop}


theorem left (h : ∀ᶠ l in (W (n+1)).toFilter, P l) :
    ∀ᶠ l in (W (n+1+1)).toFilter, P (l.take (n+1)) := initial h 1

theorem right (h : ∀ᶠ l in (W (n+1)).toFilter, P l) :
    ∀ᶠ l in (W (n+1+1)).toFilter, P (l.drop 1) := by
  rw [Nat.add_comm (n+1) 1]
  exact suffix h 1

theorem agree (n : ℕ) (l : List ℕ) :
    (l.take (n+1)).drop 1 = (l.drop 1).take n := by rw [List.drop_take,Nat.add_sub_cancel]

variable {R S : β → β → Prop}

theorem Regular.pull (u : Regular R) (A : α → β) : Regular (fun x y => R (A x) (A y)) :=
  fun n X => u n (A ∘ X)

theorem Regular.both (u : Regular R) (v : Regular S) : Regular (fun x y => R x y ∧ S x y) :=
  fun n X => (u n X).and (v n X)

theorem Regular.weaken (u : Regular R) (h : ∀ x y, R x y → S x y) : Regular S :=
  fun n X => (u n X).mono fun _ => h _ _

theorem Regular.all {ι : Type*} (T : Finset ι) (D : ι → β → β → Prop)
    (h : ∀ i, Regular (D i)) : Regular (fun x y => ∀ i ∈ T, D i x y) :=
  fun n X => (eventually_all_finset T).mpr fun i _ => h i n X

theorem regular_flag (A : α → Prop) : Regular (fun x y => A x ↔ A y) := by
  intro n X
  rcases (W n).em (fun l => A (X l)) with h|h
  · have r := suffix h 1
    rw [Nat.add_comm 1 n] at r
    exact ((initial h 1).and r).mono fun _ v => iff_of_true v.1 v.2
  have r := suffix h 1
  rw [Nat.add_comm 1 n] at r
  exact ((initial h 1).and r).mono fun _ v => iff_of_false v.1 v.2

theorem Regular.forward [Nonempty β] (u : Regular R) (A : α → Set β) :
    Regular (fun x y => ∀ a ∈ A x, ∃ b ∈ A y, R a b) := by
  classical
  intro n X
  by_contra k
  let Bad (l : List ℕ) (a : β) := a ∈ A (X (l.take n)) ∧
    ∀ b ∈ A (X (l.drop 1)), ¬R a b
  have bad : ∀ᶠ l in (W (n+1)).toFilter, ∃ a, Bad l a := by
    apply (Ultrafilter.eventually_not.mpr k).mono
    intro l m
    obtain ⟨a,h⟩ := not_forall.mp m
    obtain ⟨i,k⟩ := Classical.not_imp.mp h
    exact ⟨a,i,fun b j r => k ⟨b,j,r⟩⟩
  let Y l := if h : ∃ a, Bad l a then h.choose else Classical.arbitrary β
  have t : ∀ᶠ l in (W (n+1)).toFilter, Bad l (Y l) :=
    bad.mono fun l h => by rw [show Y l = _ from dif_pos h]; exact h.choose_spec
  obtain ⟨l,⟨i,j⟩,p⟩ := (((left t).and (right t)).and (u (n+1) Y)).exists
  have j₀ := j.1
  rw [←agree] at j₀
  exact i.2 _ j₀ p

theorem Regular.backward [Nonempty β] (u : Regular R) (A : α → Set β) :
    Regular (fun x y => ∀ b ∈ A y, ∃ a ∈ A x, R a b) := by
  classical
  intro n X
  by_contra k
  let Bad (l : List ℕ) (b : β) := b ∈ A (X (l.drop 1)) ∧
    ∀ a ∈ A (X (l.take n)), ¬R a b
  have bad : ∀ᶠ l in (W (n+1)).toFilter, ∃ b, Bad l b := by
    apply (Ultrafilter.eventually_not.mpr k).mono
    intro l m
    obtain ⟨a,h⟩ := not_forall.mp m
    obtain ⟨i,k⟩ := Classical.not_imp.mp h
    exact ⟨a,i,fun b j r => k ⟨b,j,r⟩⟩
  let Y l := if h : ∃ b, Bad l b then h.choose else Classical.arbitrary β
  have t : ∀ᶠ l in (W (n+1)).toFilter, Bad l (Y l) :=
    bad.mono fun l h => by rw [show Y l = _ from dif_pos h]; exact h.choose_spec
  obtain ⟨l,⟨i,j⟩,p⟩ := (((left t).and (right t)).and (u (n+1) Y)).exists
  have i₀ := i.1
  rw [agree] at i₀
  exact j.2 _ i₀ p

theorem Regular.pairs {R : α → α → Prop} (u : Regular R) (f : ℕ → α) (N : ℕ) :
    ∃ i j, N ≤ i ∧ i < j ∧ R (f i) (f j) := by
  have z := u 1 (fun l => f (l.headD 0))
  rw [succ] at z
  obtain ⟨i,k,h⟩ := (z.and ((eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop)).exists
  rw [succ] at k
  obtain ⟨j,m,l⟩ := (k.and ((eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact ⟨i,j,h,l,zero.mp m⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.left
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.right
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.agree
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.pull
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.both
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.weaken
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.all
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.regular_flag
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.forward
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.backward
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExchangeWindows.Regular.pairs
