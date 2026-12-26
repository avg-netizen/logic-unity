-- Origin: logic-lineages, module Proofs.N61.PureHigherTargetWidth; 68 of 131 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.ChainedDivisibility
import Proofs.N61.FiniteDisplacements
import Proofs.N61.HigherIncoming
import Proofs.N61.RespectContinuity

/-! # PureHigherTargetWidth

7 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`LateChains`, `higher_target_late_chains`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

def LateChains (R : Rows) (m : ℕ) (a : Ord) : Prop :=
  ∀ p<a, ∃ f : Fin (m+1)→Ord, (∀ i, f i<a) ∧ p<f 0 ∧
    (∀ i : Fin m, f i.castSucc < f i.succ ∧ R 1 (f i.castSucc) (f i.succ))

private def lateChainMatrix (m : ℕ) : Matrix :=
  .neg (.conj (.neg (.le 0 (m+1))) (.conj (chainMatrix m) (chainEdges m)))

private theorem lateChainMatrix_scope (m : ℕ) :
    (lateChainMatrix m).inScope ([1,m+1].sum+0) := by
  rw [show ([1,m+1] : List ℕ).sum+0=m+2 by simp; omega]
  exact (show (0<m+2 ∧ m+1<m+2) ∧ (chainMatrix m).inScope (m+2) ∧ (chainEdges m).inScope (m+2) from
    ⟨⟨by omega,by omega⟩,chainMatrix_scope m,chainEdges_scope m⟩)

private theorem lateChainMatrix_eval {R : Rows} {A : ℕ→Prop} {b : Bool}
    (h1 : A 1) (m : ℕ) (w : Fin 1→Ord) (u : Fin (m+1)→Ord) (v : ℕ→Ord) :
    ¬ (lateChainMatrix m).eval R A b (push (m+1) u (push 1 w v)) ↔
      w 0<u 0 ∧ (∀ i : Fin m, u i.castSucc < u i.succ ∧ R 1 (u i.castSucc) (u i.succ)) := by
  let env := push (m+1) u (push 1 w v)
  have h0 : env 0=u 0 := dif_pos (Nat.succ_pos _)
  have hp : env (m+1)=w 0 := by simp [env,push]
  change ¬¬ ((¬ env 0≤env (m+1)) ∧ (chainMatrix m).eval R A b env ∧ (chainEdges m).eval R A b env) ↔ _
  rw [not_not,h0,hp,chainMatrix_eval,chainEdges_eval _ _ _ h1]
  simp only [not_le]
  refine and_congr_right (fun _ => ⟨fun H i => ?_,fun H => ⟨?_,?_⟩⟩)
  · have hV : env i.val=u i.castSucc := dif_pos (by omega)
    have hW : env (i.val+1)=u i.succ := dif_pos (by omega)
    simpa only [hV,hW] using And.intro (H.1 i.val i.isLt) (H.2 i.val i.isLt)
  · intro i hi
    let j : Fin m := ⟨i,hi⟩
    have hV : env i=u j.castSucc := dif_pos (by omega)
    have hW : env (i+1)=u j.succ := dif_pos (by omega)
    simpa only [hV,hW] using (H j).1
  · intro i hi
    let j : Fin m := ⟨i,hi⟩
    have hV : env i=u j.castSucc := dif_pos (by omega)
    have hW : env (i+1)=u j.succ := dif_pos (by omega)
    simpa only [hV,hW] using (H j).2

theorem lateChains_iff_not_sigma {R : Rows} {A : ℕ→Prop} {b : Bool}
    (h1 : A 1) (m : ℕ) (a : Ord) :
    LateChains R m a ↔ ¬ sigma R A b a (lateChainMatrix m) [1,m+1] (fun _ => 0) := by
  rw [sigma_two]
  push Not
  constructor
  · intro H w hw
    obtain ⟨u,hu,hp,hU⟩ := H (w 0) (hw 0)
    exact ⟨u,hu,(lateChainMatrix_eval h1 m w u _).2 ⟨hp,hU⟩⟩
  · intro H p hp
    obtain ⟨u,hu,hU⟩ := H (fun _ => p) (fun _ => hp)
    exact ⟨u,hu,(lateChainMatrix_eval h1 m _ u _).1 hU⟩

theorem lateChains_of_cofinal_first {R : Rows} {A : ℕ→Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) {a : Ord}
    (hC : ∀ p<a, ∃ x<a, p<x ∧ R 1 x a) (m : ℕ) : LateChains R m a := by
  intro p hp
  let F (x : Set.Iio a) : Set.Iio a := ⟨(hC x.val x.2).choose,(hC x.val x.2).choose_spec.1⟩
  have step (x : Set.Iio a) : x<F x ∧ R 1 (F x).val a := (hC x.val x.2).choose_spec.2
  let iter : ℕ→Set.Iio a := Nat.rec (F ⟨p,hp⟩) (fun _ x => F x)
  have hV (i : ℕ) : R 1 (iter i).val a := by
    cases i
    · exact (step ⟨p,hp⟩).2
    · exact (step (iter _)).2
  let u (i : Fin (m+1)) := (iter i.val).val
  refine ⟨u,fun i => (iter i.val).2,(step ⟨p,hp⟩).1,fun i => ?_⟩
  have hLt : u i.castSucc < u i.succ := (step (iter i.val)).1
  exact ⟨hLt,rowOne_between hR h1 hLt.le (iter (i.val+1)).2.le (hV i.val)⟩

theorem higher_target_late_chains {R : Rows} {A : ℕ→Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) {k : ℕ} (hk : 2≤k) (hK : A k)
    {a c : Ord} (hac : a<c) (he : R k a c) (m : ℕ) : LateChains R m c := by
  have hL := lateChains_of_cofinal_first hR h1 (strict_higher_incoming_rowOne hR h1 hk hK hac he) m
  have H := presented_row_formula hR hK he [1,m+1] (by simpa using hk) 0 _
    (lateChainMatrix_scope m) (fun _ => 0) (fun _ no => False.elim (Nat.not_lt_zero _ no))
  exact (lateChains_iff_not_sigma h1 m c).2 (H.not.mp ((lateChains_iff_not_sigma h1 m a).1 hL))

end Proofs.N61
