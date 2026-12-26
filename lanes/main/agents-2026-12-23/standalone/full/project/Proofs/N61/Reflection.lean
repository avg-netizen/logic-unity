-- Origin: logic-lineages, module Proofs.N61.Reflection; 78 of 102 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.Unbounded

/-! # Reflection

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`Request`, `Request.env`, `Request.selected`, `selected_correct`, `nextBound`, `lt_nextBound`,
`selected_below_next`, `reflectAbove`, `lt_reflectAbove`, `reflectAbove_closed`, `exists_reflecting_above`,
`presenting_row_of_closed`.
-/

namespace Proofs.N61

open Classical Ordinal OriginalProblems.Patterns

structure Request (α : Ord) where
  matrix : Matrix
  first : ℕ
  rest : List ℕ
  count : ℕ
  params : Fin count → α.ToType

noncomputable def Request.env {α : Ord} (q : Request α) (i : ℕ) : Ord :=
  if h : i < q.count then (q.params ⟨i,h⟩).toOrd else 0

noncomputable def Request.selected (R : Rows) (A : ℕ → Prop) (additive : Bool) {α : Ord}
    (q : Request α) : Fin q.first → Ord :=
  if h : ∃ a : Fin q.first → Ord, ¬ wholeSigma R A additive q.matrix q.rest (prepend a q.env)
  then h.choose else fun _ => 0

theorem selected_correct {R : Rows} {A : ℕ → Prop} {additive : Bool} {α : Ord} {q : Request α}
    (h : wholeSigma R A additive q.matrix (q.first :: q.rest) q.env) :
    ¬ wholeSigma R A additive q.matrix q.rest (prepend (q.selected R A additive) q.env) := by
  unfold Request.selected
  rw [dif_pos (show ∃ a : Fin q.first → Ord, ¬ wholeSigma R A additive q.matrix q.rest (prepend a q.env) from h)]
  exact h.choose_spec

noncomputable def nextBound (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord) : Ord :=
  max (Order.succ α) (⨆ q : (q : Request α) × Fin q.first, q.1.selected R A additive q.2 + 1)

theorem lt_nextBound (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord) :
    α < nextBound R A additive α :=
  (Order.lt_succ α).trans_le (le_max_left _ _)

theorem selected_below_next (R : Rows) (A : ℕ → Prop) (additive : Bool) {α : Ord} (q : Request α)
    (i : Fin q.first) : q.selected R A additive i < nextBound R A additive α := by
  have h := Ordinal.lt_iSup_add_one
    (fun q : (q : Request α) × Fin q.first => q.1.selected R A additive q.2) ⟨q,i⟩
  exact h.trans_le (le_max_right _ _)

noncomputable def growth (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord) : ℕ → Ord
  | 0 => α
  | n+1 => nextBound R A additive (growth R A additive α n)

theorem growth_mono (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord) :
    StrictMono (growth R A additive α) :=
  strictMono_nat_of_lt_succ (fun _ => lt_nextBound R A additive _)

noncomputable def reflectAbove (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord) : Ord :=
  ⨆ n, growth R A additive α n

theorem lt_reflectAbove (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord) :
    α < reflectAbove R A additive α :=
  (growth_mono R A additive α (show 0 < 1 by decide)).trans_le (Ordinal.le_iSup (growth R A additive α) 1)

theorem finite_params_stage (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord)
    (n : ℕ) (v : ℕ → Ord) (hv : ∀ i < n, v i < reflectAbove R A additive α) :
    ∃ s : ℕ, ∀ i < n, v i < growth R A additive α s := by
  have h (i : Fin n) : ∃ s : ℕ, v i < growth R A additive α s :=
    Ordinal.lt_iSup_iff.mp (hv i i.isLt)
  choose s hs using h
  let u := Finset.univ.sup s
  refine ⟨u,fun i hi => ?_⟩
  exact (hs ⟨i,hi⟩).trans_le ((growth_mono R A additive α).monotone
    (Finset.le_sup (f := s) (Finset.mem_univ (⟨i,hi⟩ : Fin n))))

theorem reflectAbove_closed (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord) :
    WitnessClosed R A additive (reflectAbove R A additive α) := by
  intro p k ks n v hp hv hSat
  obtain ⟨s,hs⟩ := finite_params_stage R A additive α n v hv
  let a := growth R A additive α s
  let q : Request a :=
    ⟨p,k,ks,n,fun i => Ordinal.ToType.mk ⟨v i, hs i i.isLt⟩⟩
  have hEnv (i : ℕ) (hi : i < n) : v i = q.env i := by
    change v i = if h : i < n then (Ordinal.ToType.mk (o := a) ⟨v i,hs i h⟩).toOrd.val else 0
    rw [dif_pos hi]
    exact (congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply (⟨v i,hs i hi⟩ : Set.Iio a))).symm
  have h := selected_correct (q := q) ((whole_env p (k::ks) n v q.env hp hEnv).mp hSat)
  let w := q.selected R A additive
  refine ⟨w,fun i => (selected_below_next R A additive q i).trans_le
    (Ordinal.le_iSup (growth R A additive α) (s+1)),fun hs => h ?_⟩
  have e : ks.sum+(k+n) = (k::ks).sum+n := by simp only [List.sum_cons]; omega
  exact (whole_env p ks (k+n) _ _ (e.symm ▸ hp) (prepend_env w hEnv)).mp hs

/-- Every starting ordinal has a larger initial segment agreeing with the
unbounded pattern structure on all finite prenex formulas. -/
theorem exists_reflecting_above (R : Rows) (A : ℕ → Prop) (additive : Bool) (α : Ord) :
    ∃ b : Ord, α < b ∧ WitnessClosed R A additive b :=
  ⟨reflectAbove R A additive α,lt_reflectAbove R A additive α,reflectAbove_closed R A additive α⟩

theorem presenting_row_of_closed {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {a b : Ord} (hab : a ≤ b) (ha : WitnessClosed R A additive a) (hb : WitnessClosed R A additive b)
    {k : ℕ} (hk : 0 < k) (hA : A k) : R k a b := by
  refine (hR.2 k hk hA a b).mpr ⟨hab,?_⟩
  intro ks _ n p hp v hv
  exact (reflect_sigma ha p ks n v hp hv).trans
    (reflect_sigma hb p ks n v hp (fun i hi => (hv i hi).trans_le hab)).symm

end Proofs.N61
