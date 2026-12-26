-- Origin: logic-lineages, module Proofs.Dec9.IV6EpsilonGrowthPlan; 143 of 170 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6PolynomialTermMoves

/-! # IV6EpsilonGrowthPlan

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8.EpsTerm:
`epsPowSum`, `epsPowSum_member_le`, `eps_exponent_plan`, `val_mono_atoms`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Proofs.Dec8 Classical

open scoped Ordinal

universe u

namespace EpsTerm

variable {ι : Type u}

noncomputable def epsPowSum (f : ι → Ord) : List (EpsTerm ι) → Ord
  | [] => 0
  | t::ts => (ω : Ord)^t.val f + epsPowSum f ts

theorem epsPowSum_append (f : ι → Ord) (xs ys : List (EpsTerm ι)) :
    epsPowSum f (xs++ys) = epsPowSum f xs+epsPowSum f ys := by
  induction xs with
  | nil => simp [epsPowSum]
  | cons x xs ih => simp [epsPowSum,ih,add_assoc]

theorem epsPowSum_repeat (f : ι → Ord) (t : EpsTerm ι) (n : ℕ) :
    epsPowSum f (List.replicate n t) = (ω : Ord)^t.val f*n := by
  induction n with
  | zero => simp [epsPowSum]
  | succ n ih =>
    rw [List.replicate_succ,epsPowSum,ih]
    have E : (1 : Ord)+(n : Ord)=((n+1 : ℕ) : Ord) := by
      rw [←Nat.cast_one,←Nat.cast_add,Nat.add_comm]
    calc
      (ω : Ord)^t.val f+ω^t.val f*n = ω^t.val f*1+ω^t.val f*n := by rw [mul_one]
      _ = ω^t.val f*((1 : Ord)+n) := (mul_add _ _ _).symm
      _ = ω^t.val f*((n+1 : ℕ) : Ord) := by rw [E]

theorem epsPowSum_member_le (f : ι → Ord) (xs : List (EpsTerm ι))
    {t : EpsTerm ι} (mem : t∈xs) : (ω : Ord)^t.val f ≤ epsPowSum f xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons y ys ih =>
    rw [epsPowSum]
    rcases List.mem_cons.mp mem with rfl|h
    · exact le_self_add
    · exact (ih h).trans le_add_self

def epsChunks : EpsTerm ι → List (EpsTerm ι)
  | .zero => []
  | .eps i => [.eps i]
  | .node e n r => List.replicate n e ++ epsChunks r

theorem epsChunks_sum (f : ι → Ord) (fe : ∀ i, (ω : Ord)^f i = f i) (t : EpsTerm ι) :
    epsPowSum f t.epsChunks = t.val f := by
  induction t with
  | zero => rfl
  | eps i => simp [epsChunks,epsPowSum,val,fe]
  | node e n r _ ih => simp [epsChunks,epsPowSum_append,epsPowSum_repeat,ih,val]

theorem epsChunks_valid (f : ι → Ord) (t : EpsTerm ι) (tv : t.Valid f) :
    ∀ s∈t.epsChunks, s.Valid f := by
  induction t with
  | zero => simp [epsChunks]
  | eps i => simp [epsChunks,Valid]
  | node e n r _ ih =>
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact (List.eq_of_mem_replicate h).symm ▸ tv.1
    · exact ih tv.2.1 s h

theorem epsChunks_support [DecidableEq ι] (t : EpsTerm ι) :
    ∀ s∈t.epsChunks, s.support ⊆ t.support := by
  induction t with
  | zero => simp [epsChunks]
  | eps i => simp [epsChunks]
  | node e n r _ ih =>
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · rw [List.eq_of_mem_replicate h]
      exact Finset.subset_union_left
    · exact (ih s h).trans Finset.subset_union_right

/-- If the root is in the hereditary support, the head exponent
is at least that root. Otherwise the smaller head would make the
tail too small to contain the root. -/
private theorem root_le_head_of_highest [LinearOrder ι] {f : ι → Ord}
    (fm : StrictMono f) (fe : ∀ i, (ω : Ord)^f i = f i)
    {e r : EpsTerm ι} {n : ℕ} {i : ι}
    (valid : (EpsTerm.node e n r).Valid f)
    (mem : i ∈ (EpsTerm.node e n r).support)
    (top : ∀ j ∈ (EpsTerm.node e n r).support, j ≤ i) :
    f i ≤ e.val f := by
  by_cases h : i ∈ e.support
  · exact atom_le_val _ valid.1 h
  · have ir : i ∈ r.support := (Finset.mem_union.mp mem).resolve_left h
    have upper : e.val f < f i := val_below_epsilon_of_atoms e (fe i) f (fun j hj => by
      have le : j ≤ i := top j (Finset.mem_union_left _ hj)
      exact fm (lt_of_le_of_ne le (fun eq=>h (eq ▸ hj))))
    have rwB := ((Ordinal.isNormal_opow one_lt_omega0).strictMono upper).trans_eq (fe i)
    exact ((atom_le_val _ valid.2.1 ir).not_gt (valid.2.2.2.1.trans rwB)).elim

/-- Expanding an exponent as a list of pure-power steps works for
all ordered epsilon interpretations, including changes to the
lower atoms. -/
theorem eps_exponent_plan [LinearOrder ι] (e : EpsTerm ι) (i : ι)
    (mem : i ∈ e.support) (top : ∀ j ∈ e.support, j ≤ i) :
    ∃ xs : List (EpsTerm ι), (e = .eps i → xs = []) ∧
      (∀ p ∈ xs,p.support ⊆ e.support) ∧
      ∀ (f : ι → Ord), StrictMono f → (∀ j,(ω : Ord)^f j = f j) → e.Valid f →
        f i+epsPowSum f xs = e.val f ∧ ∀ t∈xs,t.Valid f := by
  cases e with
  | zero => simp [support] at mem
  | eps j =>
    have ji : i = j := Finset.mem_singleton.mp mem
    subst j
    exact ⟨[],fun _=>rfl,by simp,fun _ _ _ _=>⟨add_zero _,by simp⟩⟩
  | node h n r =>
    by_cases H : h = .eps i
    · subst h
      refine ⟨List.replicate (n-1) (.eps i) ++ r.epsChunks,by simp,?_,?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h|h
        · rw [List.eq_of_mem_replicate h]
          exact Finset.subset_union_left
        · exact (epsChunks_support r p h).trans Finset.subset_union_right
      · intro f _ fe V
        refine ⟨?_,fun p hp => ?_⟩
        · rw [epsPowSum_append,epsPowSum_repeat,epsChunks_sum f fe]
          change f i+((ω : Ord)^f i*((n-1 : ℕ) : Ord)+r.val f) = (ω : Ord)^f i*n+r.val f
          rw [fe,←add_assoc]
          have En : 1+(n-1) = n := by have pn := V.2.2.1; omega
          have Cn : (1 : Ord)+((n-1 : ℕ) : Ord) = (n : Ord) := by
            rw [←Nat.cast_one,←Nat.cast_add,En]
          have E := (mul_add (f i) 1 (((n-1 : ℕ) : Ord))).symm
          rw [mul_one,Cn] at E
          rw [E]
        · rcases List.mem_append.mp hp with h|h
          · rw [List.eq_of_mem_replicate h]
            trivial
          · exact epsChunks_valid f r V.2.1 p h
    · refine ⟨List.replicate n h++r.epsChunks,by simp,?_,?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h|h
        · rw [List.eq_of_mem_replicate h]
          exact Finset.subset_union_left
        · exact (epsChunks_support r p h).trans Finset.subset_union_right
      · intro f fm fe V
        refine ⟨?_,fun p hp=>?_⟩
        · rw [epsPowSum_append,epsPowSum_repeat,epsChunks_sum f fe]
          change f i+((ω : Ord)^h.val f*n+r.val f) = (ω : Ord)^h.val f*n+r.val f
          have rootLe := root_le_head_of_highest fm fe V mem top
          have strict : f i < h.val f := lt_of_le_of_ne rootLe
            (fun E=>H ((EpsTerm.compare_valid fm fe h (.eps i) V.1 trivial).2.mp E.symm))
          have dp : f i < (ω : Ord)^h.val f :=
            (fe i).symm.trans_lt ((Ordinal.isNormal_opow one_lt_omega0).strictMono strict)
          exact Ordinal.add_of_omega0_opow_le dp (omega_term_ge_head _ V.2.2.1 _)
        · rcases List.mem_append.mp hp with h|h
          · exact (List.eq_of_mem_replicate h).symm ▸ V.1
          · exact epsChunks_valid f r V.2.1 p h

theorem val_mono_atoms (t : EpsTerm ι) {f g : ι → Ord} (h : ∀ i, f i ≤ g i) :
    t.val f ≤ t.val g := by
  induction t with
  | zero => exact le_rfl
  | eps i => exact h i
  | node e n r ihE ihR =>
    exact add_le_add (mul_le_mul_left ((Ordinal.isNormal_opow one_lt_omega0).monotone ihE) _) ihR

end EpsTerm

end Proofs.Dec8
