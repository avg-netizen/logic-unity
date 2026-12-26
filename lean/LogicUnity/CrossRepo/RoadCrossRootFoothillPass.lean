import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Data.List.Lex
import Mathlib.Logic.Hydra

/-!
# Ranks of a rewriting system with normal elements, without ordinals

A foothill (region N, lane A, 26 December 2026), made general from lane D's `RoadFootIndexRank.rank_eq`. General systems only.

`St x y`: one step leads from `x` to `y`. The normal elements are given by a linearly ordered type `N` and a map `w : N → X` (for example a subtype).
`E x t`: "`x` is at most the normal element `t`"; any relation that does what `Passing` asks. The rank is taken under **all** steps from `w t`,
also those that leave the normal elements.

* `Passing`: the three facts. `refl`: a normal element is at most itself. `fall`: a step from something at most `t` leads to something at most some `r < t`.
  `pass`: if `s < t`, some steps from `t` lead to a normal `r` with `s ≤ r`.
* `wf`, `acc`: **the normal elements are well-ordered if all runs from them end, and the other way round.**
* `rank_eq`: **the rank of a normal element is the order type of the normal elements below it.** `rank_surj`: all smaller ranks occur.
* `Passing.of_plain`: the case in which no step leaves the normal elements. `Passing.of_sim`: the facts are known for some of the steps only, and all
  steps are simulated by these.
* `Rows`: an example. In a falling list over a well-order the last entry is replaced by finitely many copies of a smaller one.
-/

namespace LogicUnity.CrossRepo.RoadCrossRootFoothillPass
open Relation Ordinal
universe u

variable {X N : Type u} [LinearOrder N]

/-- The three facts. -/
structure Passing (St : X → X → Prop) (w : N → X) (E : X → N → Prop) : Prop where
  refl : ∀ t, E (w t) t
  fall : ∀ {x t y}, E x t → St x y → ∃ r < t, E y r
  pass : ∀ {s t}, s < t → ∃ r, TransGen St (w t) (w r) ∧ s ≤ r

/-- No step leaves the normal elements. -/
theorem Passing.of_plain {St : X → X → Prop} {w : N → X} (fall : ∀ {t y}, St (w t) y → ∃ r < t, w r = y)
    (pass : ∀ {s t}, s < t → ∃ r, St (w t) (w r) ∧ s ≤ r) : Passing St w fun x t => w t = x where
  refl _ := rfl
  fall := by rintro _ t y rfl h; exact fall h
  pass h := (pass h).imp fun _ h => ⟨.single h.1, h.2⟩

/-- The facts are known for the steps `Mx`; every step is answered by such steps, up to a relation `E`, "at most". -/
theorem Passing.of_sim {St Mx : X → X → Prop} {w : N → X} {E : X → X → Prop} (sub : ∀ {x y}, Mx x y → TransGen St x y)
    (refl : ∀ t, E (w t) (w t)) (sim : ∀ {x y t}, St x y → E x (w t) → ∃ y', TransGen Mx (w t) y' ∧ E y y')
    (fall : ∀ {t y}, Mx (w t) y → ∃ r < t, w r = y) (pass : ∀ {s t}, s < t → ∃ r, Mx (w t) (w r) ∧ s ≤ r) :
    Passing St w fun x t => E x (w t) where
  refl := refl
  fall {x t y} e h := by
    obtain ⟨y', c, e'⟩ := sim h e
    have : ∃ r < t, w r = y' := by
      clear e'
      induction c with
      | single c => exact fall c
      | tail _ c ih =>
        obtain ⟨r, l, rfl⟩ := ih
        obtain ⟨r', l', e⟩ := fall c
        exact ⟨r', l'.trans l, e⟩
    obtain ⟨r, l, rfl⟩ := this
    exact ⟨r, l, e'⟩
  pass h := (pass h).imp fun _ h => ⟨sub h.1, h.2⟩

section main
variable {St : X → X → Prop} {w : N → X} {E : X → N → Prop} (P : Passing St w E)
include P

theorem acc_of {x : X} (a : Acc (fun v w => St w v) x) : ∀ t, w t = x → Acc (· < ·) t := by
  have b : Acc (TransGen fun v w => St w v) x := a.transGen
  clear a
  induction b with
  | intro x _ ih =>
    rintro t rfl
    refine ⟨_, fun s hs => ?_⟩
    obtain ⟨r, c, l⟩ := P.pass hs
    have a' := ih (w r) (transGen_swap.2 c) r rfl
    rcases l.eq_or_lt with rfl | l
    exacts [a', a'.inv l]
/-- **If all runs from normal elements end, the normal elements are well-ordered.** -/
theorem wf (a : ∀ t, Acc (fun v w => St w v) (w t)) : WellFoundedLT N := ⟨⟨fun t => acc_of P (a t) t rfl⟩⟩

variable [WellFoundedLT N]
theorem acc_le (t : N) : ∀ x, E x t → ∃ a : Acc (fun v w => St w v) x, a.rank ≤ typein (α := N) (· < ·) t := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    intro x e
    have st : ∀ y, St x y → ∃ a : Acc (fun v w => St w v) y, a.rank < typein (α := N) (· < ·) t := fun y s => by
      obtain ⟨r, l, e'⟩ := P.fall e s
      obtain ⟨a, h⟩ := ih r l y e'
      exact ⟨a, h.trans_lt ((typein_lt_typein (· < ·)).2 l)⟩
    refine ⟨⟨_, fun y s => (st y s).1⟩, ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun ⟨y, s⟩ => Order.succ_le_of_lt (st y s).2
/-- **If the normal elements are well-ordered, all runs from them end**, and from everything that is at most a normal element. -/
theorem acc {x : X} {t : N} (e : E x t) : Acc (fun v w => St w v) x := (acc_le P t x e).1

omit P [WellFoundedLT N] in
theorem rank_trans {x y : X} (h : Acc (fun v w => St w v) x) (c : TransGen St x y) : ∃ h' : Acc (fun v w => St w v) y, h'.rank < h.rank := by
  induction c with
  | single c => exact ⟨h.inv c, Acc.rank_lt_of_rel h c⟩
  | tail _ c ih => obtain ⟨h', l⟩ := ih; exact ⟨h'.inv c, (Acc.rank_lt_of_rel h' c).trans l⟩

theorem le_rank (t : N) (a : Acc (fun v w => St w v) (w t)) : typein (α := N) (· < ·) t ≤ a.rank := by
  induction o : a.rank using WellFoundedLT.induction generalizing t with
  | _ o ih =>
    subst o
    refine le_of_forall_lt fun o ho => ?_
    obtain ⟨s, rfl⟩ := typein_surj (α := N) (· < ·) (ho.trans (typein_lt_type (· < ·) t))
    obtain ⟨r, c, l⟩ := P.pass ((typein_lt_typein (· < ·)).1 ho)
    obtain ⟨a', h⟩ := rank_trans a c
    exact (((typein_le_typein (· < ·)).2 (not_lt.2 l)).trans (ih _ h r a' rfl)).trans_lt h

omit P in
theorem typein_eq (t : N) : typein (α := N) (· < ·) t = typeLT {s : N // s < t} := (type_subrel (α := N) (· < ·) t).symm
/-- **The rank of a normal element under all steps is the order type of the normal elements below it.** -/
theorem rank_eq (t : N) (a : Acc (fun v w => St w v) (w t)) : a.rank = typeLT {s : N // s < t} :=
  ((acc_le P t _ (P.refl t)).2.antisymm (le_rank P t a)).trans (typein_eq t)
/-- What is at most `t` has at most this rank. -/
theorem rank_le {x : X} {t : N} (e : E x t) (a : Acc (fun v w => St w v) x) : a.rank ≤ typeLT {s : N // s < t} :=
  (acc_le P t x e).2.trans (typein_eq t).le
/-- All smaller ordinals are ranks of smaller normal elements. -/
theorem rank_surj {t : N} (a : Acc (fun v w => St w v) (w t)) {o : Ordinal.{u}} (h : o < a.rank) :
    ∃ s < t, ∀ b : Acc (fun v w => St w v) (w s), b.rank = o := by
  rw [rank_eq P t a, ← typein_eq] at h
  obtain ⟨s, rfl⟩ := typein_surj (α := N) (· < ·) (h.trans (typein_lt_type (· < ·) t))
  exact ⟨s, (typein_lt_typein (· < ·)).1 h, fun b => (rank_eq P s b).trans (typein_eq s).symm⟩
/-- Greater normal elements have greater ranks. -/
theorem rank_lt {s t : N} (h : s < t) (a : Acc (fun v w => St w v) (w s)) (b : Acc (fun v w => St w v) (w t)) : a.rank < b.rank := by
  rw [rank_eq P s a, rank_eq P t b, ← typein_eq, ← typein_eq]; exact (typein_lt_typein (· < ·)).2 h
end main

/-! ### Example: falling lists -/
namespace Rows
variable {α : Type u} [LinearOrder α]
/-- The last entry is replaced by `n` copies of a smaller one; `n = 0`: it goes away. -/
inductive St : List α → List α → Prop
  | rep (L a b n) : b < a → St (L ++ [a]) (L ++ List.replicate n b)
  | off (L a) : St (L ++ [a]) L
/-- Falling lists, compared at the first difference; a beginning is smaller. -/
abbrev Fall (α : Type u) [LinearOrder α] := {l : List α // l.Pairwise (· ≥ ·)}

theorem lt_snoc (L : List α) (a) : L < L ++ [a] := by
  induction L with
  | nil => exact List.nil_lt_cons _ _
  | cons x L ih => exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, ih⟩)
theorem rep_lt (L : List α) {a b} (h : b < a) (n) : L ++ List.replicate n b < L ++ [a] := by
  induction L with
  | nil => cases n with
    | zero => exact List.nil_lt_cons _ _
    | succ n => exact List.cons_lt_cons_iff.2 (.inl h)
  | cons x L ih => exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, ih⟩)
theorem le_rep {b : α} : ∀ S : List α, (∀ x ∈ S, x ≤ b) → S ≤ List.replicate S.length b
  | [], _ => le_rfl
  | x :: S, h => by
    rcases (h x (by simp)).eq_or_lt with rfl | l
    · rcases (le_rep S fun y hy => h y (by simp [hy])).eq_or_lt with e | l
      · exact (congrArg (x :: ·) e).le
      · exact (List.cons_lt_cons_iff.2 (.inr ⟨rfl, l⟩)).le
    · exact (List.cons_lt_cons_iff.2 (.inl l)).le
theorem fall {t : Fall α} {y} (h : St t.1 y) : ∃ r < t, r.1 = y := by
  obtain ⟨t, ht⟩ := t
  cases h with
  | rep L a b n h =>
    obtain ⟨h1, -, h2⟩ := List.pairwise_append.1 ht
    refine ⟨⟨_, List.pairwise_append.2 ⟨h1, List.pairwise_replicate.2 (.inr le_rfl), fun x hx y hy => ?_⟩⟩, rep_lt L h n, rfl⟩
    rw [List.eq_of_mem_replicate hy]; exact h.le.trans (h2 x hx a (by simp))
  | off _ a => exact ⟨⟨_, (List.pairwise_append.1 ht).1⟩, lt_snoc _ a, rfl⟩
theorem nil_le' : ∀ L : List α, [] ≤ L | [] => le_rfl | _ :: _ => (List.nil_lt_cons _ _).le
/-- Each smaller falling list is passed by one step. -/
theorem pass' : ∀ {s t : List α}, s.Pairwise (· ≥ ·) → s < t → ∃ r, St t r ∧ s ≤ r
  | _, [], _, h => absurd h (List.not_lt_nil _)
  | [], a :: t, _, _ => by
    rcases List.eq_nil_or_concat (a :: t) with e | ⟨L, b, e⟩
    · cases e
    · rw [e, List.concat_eq_append]; exact ⟨L, .off L b, nil_le' L⟩
  | b :: s, a :: t, hs, h => by
    have key : ∀ {t r}, St t r → St (a :: t) (a :: r) := fun k => by
      cases k with
      | rep L c d n k => exact St.rep (a :: L) c d n k
      | off _ c => exact St.off (a :: _) c
    rcases List.cons_lt_cons_iff.1 h with q | ⟨rfl, q⟩
    · rcases List.eq_nil_or_concat t with rfl | ⟨L, c, rfl⟩
      · exact ⟨_, St.rep [] a b (s.length + 1) q, le_rep (b :: s) fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [le_rfl, (List.pairwise_cons.1 hs).1 x hx]⟩
      · rw [List.concat_eq_append]
        exact ⟨a :: L, St.off (a :: L) c, (List.cons_lt_cons_iff.2 (.inl q)).le⟩
    · obtain ⟨r, c, l⟩ := pass' (List.pairwise_cons.1 hs).2 q
      refine ⟨_, key c, ?_⟩
      rcases l.eq_or_lt with rfl | l
      exacts [le_rfl, (List.cons_lt_cons_iff.2 (.inr ⟨rfl, l⟩)).le]
theorem passing : Passing St (fun t : Fall α => t.1) fun x t => t.1 = x := .of_plain fall fun {s t} h => by
  obtain ⟨r, c, l⟩ := pass' s.2 h
  obtain ⟨r', _, rfl⟩ := fall c
  exact ⟨r', c, l⟩
variable [WellFoundedLT α]
/-- All runs end, from every list (Mathlib's hydra game on multisets). -/
theorem ends (l : List α) : Acc (fun v w => St w v) l := by
  have h : WellFounded (CutExpand fun a b : α => a < b) := WellFounded.cutExpand wellFounded_lt
  refine Subrelation.accessible (r := InvImage (CutExpand fun a b : α => a < b) fun l : List α => (l : Multiset α)) (fun {v w} c => ?_)
    (InvImage.accessible _ (h.apply _))
  cases c with
  | rep L a b n h =>
    refine ⟨Multiset.replicate n b, a, fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact h, ?_⟩
    simp only [← Multiset.coe_add, ← Multiset.coe_replicate, Multiset.coe_singleton]; exact add_right_comm _ _ _
  | off L a => exact ⟨0, a, by simp, by simp only [← Multiset.coe_add, Multiset.coe_singleton, add_zero]⟩
instance : WellFoundedLT (Fall α) := wf passing fun t => ends t.1
/-- The rank of a falling list is the order type of the falling lists below it. -/
theorem rank (t : Fall α) : (ends t.1).rank = typeLT {s : Fall α // s < t} := rank_eq passing t _
end Rows
end LogicUnity.CrossRepo.RoadCrossRootFoothillPass
