-- Origin: logic-lineages, module Proofs.N61.Unbounded; 54 of 71 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import OriginalProblems.Patterns

/-! # Unbounded

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`prepend`, `wholeSigma`, `prepend_env`, `whole_env`, `WitnessClosed`, `reflect_sigma`.
-/

namespace Proofs.N61

open Classical Ordinal OriginalProblems.Patterns

noncomputable def prepend {k : ℕ} (a : Fin k → Ord) (v : ℕ → Ord) (i : ℕ) : Ord :=
  if h : i < k then a ⟨i,h⟩ else v (i-k)

def wholeSigma (R : Rows) (A : ℕ → Prop) (additive : Bool) (p : Matrix) :
    List ℕ → (ℕ → Ord) → Prop
  | [], v => p.eval R A additive v
  | k :: ks, v => ∃ a : Fin k → Ord, ¬ wholeSigma R A additive p ks (prepend a v)

theorem eval_env {R : Rows} {A : ℕ → Prop} {additive : Bool} {n : ℕ} {v w : ℕ → Ord}
    (hv : ∀ i < n, v i = w i) :
    ∀ (p : Matrix), p.inScope n → (p.eval R A additive v ↔ p.eval R A additive w)
  | .eqn i j, ⟨hi,hj⟩ => by simp only [Matrix.eval, hv i hi, hv j hj]
  | .le i j, ⟨hi,hj⟩ => by simp only [Matrix.eval, hv i hi, hv j hj]
  | .row k i j, ⟨hi,hj⟩ => by simp only [Matrix.eval, hv i hi, hv j hj]
  | .add i j l, ⟨hi,hj,hl⟩ => by simp only [Matrix.eval, hv i hi, hv j hj, hv l hl]
  | .neg p, h => not_congr (eval_env hv p h)
  | .conj p q, ⟨hp,hq⟩ => and_congr (eval_env hv p hp) (eval_env hv q hq)

theorem prepend_env {k n : ℕ} (a : Fin k → Ord) {v w : ℕ → Ord}
    (hv : ∀ i < n, v i = w i) : ∀ i < k+n, prepend a v i = prepend a w i := by
  intro i hi
  by_cases h : i < k
  · simp [prepend,h]
  · simp only [prepend,dif_neg h]
    exact hv _ (by omega)

theorem whole_env {R : Rows} {A : ℕ → Prop} {additive : Bool} (p : Matrix) :
    ∀ (ks : List ℕ) (n : ℕ) (v w : ℕ → Ord), p.inScope (ks.sum+n) →
      (∀ i < n, v i = w i) →
      (wholeSigma R A additive p ks v ↔ wholeSigma R A additive p ks w)
  | [], n, v, w, h, hv => eval_env hv p (by simpa using h)
  | k :: ks, n, v, w, h, hv => by
    have e : ks.sum+(k+n) = (k::ks).sum+n := by simp only [List.sum_cons]; omega
    exact exists_congr fun a => not_congr (whole_env p ks (k+n) _ _ (e.symm ▸ h) (prepend_env a hv))

theorem prepend_below {k n : ℕ} {b : Ord} (a : Fin k → Ord) (v : ℕ → Ord)
    (ha : ∀ i, a i < b) (hv : ∀ i < n, v i < b) : ∀ i < k+n, prepend a v i < b := by
  intro i hi
  by_cases h : i < k
  · simpa only [prepend,dif_pos h] using ha ⟨i,h⟩
  · simpa only [prepend,dif_neg h] using hv (i-k) (by omega)

def WitnessClosed (R : Rows) (A : ℕ → Prop) (additive : Bool) (b : Ord) : Prop :=
  ∀ (p : Matrix) (k : ℕ) (ks : List ℕ) (n : ℕ) (v : ℕ → Ord),
    p.inScope ((k::ks).sum+n) → (∀ i < n, v i < b) →
    wholeSigma R A additive p (k::ks) v →
    ∃ a : Fin k → Ord, (∀ i, a i < b) ∧ ¬ wholeSigma R A additive p ks (prepend a v)

theorem reflect_sigma {R : Rows} {A : ℕ → Prop} {additive : Bool} {b : Ord} (h : WitnessClosed R A additive b)
    (p : Matrix) :
    ∀ (ks : List ℕ) (n : ℕ) (v : ℕ → Ord), p.inScope (ks.sum+n) → (∀ i < n, v i < b) →
      (sigma R A additive b p ks v ↔ wholeSigma R A additive p ks v)
  | [], _, _, _, _ => Iff.rfl
  | k :: ks, n, v, hp, hv => by
    have e : ks.sum+(k+n) = (k::ks).sum+n := by simp only [List.sum_cons]; omega
    constructor
    · rintro ⟨a,ha,hm⟩
      exact ⟨a,fun hw => hm ((reflect_sigma h p ks (k+n) _ (e.symm ▸ hp) (prepend_below a v ha hv)).mpr hw)⟩
    · intro hw
      obtain ⟨a,ha,hm⟩ := h p k ks n v hp hv hw
      exact ⟨a,ha,fun hs => hm ((reflect_sigma h p ks (k+n) _ (e.symm ▸ hp) (prepend_below a v ha hv)).mp hs)⟩

end Proofs.N61
