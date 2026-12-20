import LogicUnity.CrossRepo.HeightWilkenTraceMix

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal
open HeightWilkenPattern (O)
open scoped Ordinal

variable {a b c d x y : O}

variable {α β γ : Type 1} {E : α → α → Prop} {F : β → β → Prop}
variable {S T : Set α} {U : Set β}

/-!
# Ordinal bounds by residual sets

After choosing an element, retain the elements which cannot follow
it in a good pair. Bounding all such residuals by smaller ordinals
bounds the order type of every linear order reflected by the set.
Reflexivity and transitivity need not be assumed in the bookkeeping.
-/

def Rest (E : α → α → Prop) (S : Set α) (x : α) := {y | y ∈ S ∧ ¬ E x y}

inductive Budget (E : α → α → Prop) : Set α → O → Prop
  | step {S : Set α} {a : O} (r : S → O) (lt : ∀ x, r x < a)
      (next : ∀ x, Budget E (Rest E S x.1) (r x)) : Budget E S a

theorem Budget.of_rest
    (h : ∀ x ∈ S, ∃ b < a, Budget E (Rest E S x) b) : Budget E S a := by
  have q (x : S) := h x.1 x.2
  choose r l w using q
  exact .step r l w

theorem Budget.rest (p : Budget E S a) {x : α} (h : x ∈ S) :
    ∃ b < a, Budget E (Rest E S x) b := by
  cases p with
  | step r l t => exact ⟨r ⟨x,h⟩,l _,t ⟨x,h⟩⟩

theorem Budget.bound (p : Budget E S a) (f : O → α)
    (m : ∀ y < x, f y ∈ S) (bad : ∀ y z, y < z → z < x → ¬ E (f z) (f y)) :
    x ≤ a := by
  induction p generalizing x with
  | @step S a r l _ ih =>
    by_contra! u
    let q : S := ⟨f a,m _ u⟩
    exact (l q).not_ge (@ih q a (fun y h => ⟨m _ (h.trans u),bad y a h u⟩)
      fun y z g h => bad y z g (h.trans u))

theorem Budget.onto (p : Budget F U a) (f : β → α)
    (surj : ∀ x ∈ S, ∃ y ∈ U, f y = x)
    (mono : ∀ x ∈ U, ∀ y ∈ U, F x y → E (f x) (f y)) : Budget E S a := by
  induction p generalizing S with
  | @step U a r l _ ih =>
    apply of_rest
    intro x h
    obtain ⟨y,hy,rfl⟩ := surj x h
    refine ⟨_,l ⟨y,hy⟩,ih _ ?_ ?_⟩
    · rintro z ⟨hz,no⟩
      obtain ⟨w,hw,rfl⟩ := surj z hz
      exact ⟨w,⟨hw,fun g => no (mono y hy w hw g)⟩,rfl⟩
    · exact fun u hu v hv => mono u hu.1 v hv.1

theorem Budget.subset (p : Budget E S a) (h : T ⊆ S) : Budget E T a :=
  p.onto id (fun x t => ⟨x,h t,rfl⟩) fun _ _ _ _ q => q

theorem Budget.mono (p : Budget E S a) (l : a ≤ b) : Budget E S b := by
  cases p with
  | step r g t => exact .step r (fun x => (g x).trans_le l) t

theorem Budget.empty (E : α → α → Prop) : Budget E ∅ 0 :=
  .of_rest fun _ h => (Set.notMem_empty _ h).elim

theorem Budget.one (p : ∀ x ∈ S, ∀ y ∈ S, E x y) : Budget E S 1 :=
  .of_rest fun x hx => ⟨0,zero_lt_one,(empty E).subset fun y h => (h.2 (p x hx y h.1)).elim⟩

theorem Budget.union (p : Budget E S a) (q : Budget E T b) :
    Budget E (S ∪ T) (mix a b) := by
  generalize e : mix a b = c
  induction c using Ordinal.lt_wf.induction generalizing a b S T with
  | h c ih =>
    subst c
    apply of_rest
    intro x hx
    rcases hx with h|h
    · obtain ⟨r,l,t⟩ := p.rest h
      refine ⟨_,mix_strict_left l b,(ih _ (mix_strict_left l b) t q rfl).subset ?_⟩
      rintro y ⟨hy,no⟩
      exact hy.imp (fun u => ⟨u,no⟩) id
    · obtain ⟨r,l,t⟩ := q.rest h
      refine ⟨_,mix_strict_right a l,(ih _ (mix_strict_right a l) p t rfl).subset ?_⟩
      rintro y ⟨hy,no⟩
      exact hy.imp id (fun u => ⟨u,no⟩)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Budget.bound
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Budget.onto
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Budget.union

