-- Origin: logic-unity, module LogicUnity.CrossRepo.DotBuchholzWilken; 139 of 1009 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic

/-! # DotBuchholzWilken

16 of the 86 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotBuchholzWilken:
`O`, `sumL`, `Desc`, `Principal`, `Heads`, `sumL_append`, `head_le_sumL`, `sumL_lt_of`, `parts_ex`,
`parts_injective`, `merge`, `merge_mem`, `merge_desc`, `merge_sum`.
-/

namespace LogicUnity.CrossRepo.DotBuchholzWilken

open Ordinal Cardinal Set

open scoped Ordinal

abbrev O := Ordinal.{0}

variable {Ω : ℕ→O} {N : ℕ}

section Parts

def sumL (xs : List O) : O := xs.foldr (·+·) 0

abbrev Desc (xs : List O) := xs.Pairwise (·≥·)

abbrev Principal (x : O) : Prop := 0<x ∧ IsPrincipal (·+·) x

abbrev Heads (xs : List O) := ∀ x∈xs, Principal x

theorem sumL_append (xs ys : List O) : sumL (xs++ys) = sumL xs + sumL ys := by
  induction xs with
  | nil => simp [sumL]
  | cons h t ih => simpa only [List.cons_append,sumL,List.foldr_cons,add_assoc] using (congrArg (h+·) ih)

theorem sumL_repl (n : ℕ) (x : O) : sumL (List.replicate n x) = x * (n:O) := by
  induction n with
  | zero => simp [sumL]
  | succ n ih =>
    rw [List.replicate_succ]
    change x+sumL (List.replicate n x)=_
    rw [ih]
    calc
      x+x*(n:O) = x*((1:ℕ):O)+x*(n:O) := by rw [Nat.cast_one,mul_one]
      _ = x*((1+n:ℕ):O) := by rw [Nat.cast_add,mul_add]
      _ = x*((n+1:ℕ):O) := by rw [Nat.add_comm 1 n]

theorem head_le_sumL {x : O} {xs : List O} (h : x∈xs) : x ≤ sumL xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|l
    · exact le_self_add
    · exact (ih l).trans le_add_self

theorem sumL_lt_of {a : O} (p : Principal a) {xs : List O}
    (H : ∀ x∈xs,x<a) : sumL xs<a := by
  induction xs with
  | nil => exact p.1
  | cons x xs ih => exact p.2 (H x List.mem_cons_self) (ih fun y h=>H y (List.mem_cons_of_mem _ h))

theorem parts_ex (a : O) : ∃ xs : List O, sumL xs=a ∧ Desc xs ∧ Heads xs := by
  induction a using Ordinal.CNF.rec ω with
  | H0 => exact ⟨[],rfl,.nil,by intro x h; cases h⟩
  | H a h ih =>
    let p : O := ω ^ log ω a
    let c : O := a/p
    let u : O := a%p
    have pos : 0<p := opow_pos _ omega0_pos
    have cu : c<ω := div_opow_log_lt a one_lt_omega0
    obtain ⟨n,en⟩ := Ordinal.lt_omega0.1 cu
    obtain ⟨xs,r,s,T⟩ := ih
    have hsum : sumL (List.replicate n p ++ xs)=a := by
      rw [sumL_append,sumL_repl,←en,r]
      exact div_add_mod _ _
    refine ⟨List.replicate n p ++ xs,hsum,?_,?_⟩
    · unfold Desc
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),s,?_⟩
      intro x hx y hy
      have e := List.eq_of_mem_replicate hx
      subst x
      exact ((head_le_sumL hy).trans_eq r |>.trans_lt (Ordinal.mod_lt a pos.ne')).le
    · intro x hx
      rcases List.mem_append.mp hx with l|l
      · rw [List.eq_of_mem_replicate l]
        exact ⟨pos,isPrincipal_add_omega0_opow _⟩
      · exact T x l

theorem parts_injective {xs ys : List O} (hx : Desc xs) (hy : Desc ys)
    (px : Heads xs) (py : Heads ys) (e : sumL xs = sumL ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      exact ((py y List.mem_cons_self).1.trans_le (head_le_sumL List.mem_cons_self)).ne e |>.elim
  | cons x xs ih =>
    cases ys with
    | nil => exact ((px x List.mem_cons_self).1.trans_le (head_le_sumL List.mem_cons_self)).ne e.symm |>.elim
    | cons y ys =>
      have skip {a b : O} {u v : List O} (ss : Desc (a::u)) (p : Principal b)
          (lt : a<b) : sumL (a::u)<sumL (b::v) := by
        refine (sumL_lt_of p (fun z hz=>?_)).trans_le (head_le_sumL List.mem_cons_self)
        rcases List.mem_cons.mp hz with rfl|hz
        · exact lt
        · exact (((List.pairwise_cons.mp ss).1 _ hz).trans_lt lt)
      rcases lt_trichotomy x y with l|rfl|l
      · exact ((skip hx (py y List.mem_cons_self) l).ne e).elim
      · congr 1
        exact ih hx.tail hy.tail (fun z m=>px z (List.mem_cons_of_mem _ m))
          (fun z m=>py z (List.mem_cons_of_mem _ m)) ((add_left_cancel e : sumL xs=sumL ys))
      · exact ((skip hy (px x List.mem_cons_self) l).ne e.symm).elim

/-- Trim just the smaller suffix absorbed by the new leading summand. -/
noncomputable def merge (xs ys : List O) : List O :=
  match ys with
  | [] => xs
  | y::ys => xs.takeWhile (fun x=>decide (y≤x)) ++ y::ys

theorem merge_mem {xs ys : List O} {x : O} (h : x∈merge xs ys) : x∈xs ∨ x∈ys := by
  cases ys with
  | nil => exact Or.inl h
  | cons y ys =>
    unfold merge at h
    rcases List.mem_append.mp h with m|m
    · exact Or.inl ((List.takeWhile_sublist _).subset m)
    · exact Or.inr m

private theorem takes {α : Type*} {p : α → Bool} : ∀ {l : List α} {x : α},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a::as, x, h => by
      cases e : p a with
      | false => simp [e] at h
      | true =>
        simp only [List.takeWhile_cons,e,ite_true,List.mem_cons] at h
        rcases h with rfl|m
        · exact e
        · exact takes m

theorem merge_desc {xs ys : List O} (X : Desc xs) (Y : Desc ys) : Desc (merge xs ys) := by
  cases ys with
  | nil => exact X
  | cons y ys =>
    change List.Pairwise (·≥·) (xs.takeWhile (fun a=>decide (y≤a)) ++ y::ys)
    rw [List.pairwise_append]
    refine ⟨X.sublist (List.takeWhile_sublist _),Y,?_⟩
    intro x hx z hz
    have h : y≤x := by simpa using takes hx
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h
    · exact ((List.pairwise_cons.mp Y).1 z hz).trans h

theorem merge_sum {xs ys : List O} (X : Desc xs) (Y : Heads ys) :
    sumL (merge xs ys)=sumL xs+sumL ys := by
  cases ys with
  | nil => simp [merge,sumL]
  | cons y ys =>
    induction xs with
    | nil => simp [merge,sumL]
    | cons x xs ih =>
      by_cases e : y≤x
      · simp only [merge,List.takeWhile_cons,decide_eq_true e,if_true,List.cons_append]
        change x+sumL (merge xs (y::ys))= (x+sumL xs)+sumL (y::ys)
        rw [ih X.tail,add_assoc]
      · simp only [merge,List.takeWhile_cons,decide_eq_false_iff_not.mpr e,Bool.false_eq_true,if_false,List.nil_append]
        change y+sumL ys = sumL (x::xs)+(y+sumL ys)
        have yp := Y y List.mem_cons_self
        have lt := sumL_lt_of yp (xs:=x::xs) fun z hz=>by
          rcases List.mem_cons.mp hz with rfl|hz
          · exact lt_of_not_ge e
          · exact ((List.pairwise_cons.mp X).1 z hz).trans_lt (lt_of_not_ge e)
        rw [←add_assoc,yp.2.add_eq_right lt]

end Parts

end LogicUnity.CrossRepo.DotBuchholzWilken
