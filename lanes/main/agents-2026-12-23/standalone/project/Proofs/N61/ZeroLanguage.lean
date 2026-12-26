-- Origin: logic-lineages, module Proofs.N61.ZeroLanguage; 12 of 150 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.FixedPoint
import OriginalProblems.Patterns

/-! # ZeroLanguage

2 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`push`, `zero_row_strict_impossible`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

def push (k : ℕ) (w : Fin k → Ord) (v : ℕ → Ord) (i : ℕ) : Ord :=
  if h : i < k then w ⟨i,h⟩ else v (i-k)

theorem zero_row_strict_impossible {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {k : ℕ} (hk : 0 < k) (hA : A k) {b : Ord} (hb : 0 < b) : ¬ R k 0 b := by
  intro h
  have H := (hR.2 k hk hA 0 b).mp h
  let p : Matrix := .neg (.eqn 0 0)
  have he : sigma R A additive b p [1] (fun _ => 0) :=
    ⟨fun _ => 0,fun _ => hb,fun hh => hh rfl⟩
  obtain ⟨w,hw,_⟩ := (H.2 [1] (by simpa using (Nat.succ_le_of_lt hk)) 0 p (by simp [p,Matrix.inScope]) (fun _ => 0)
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))).mpr he
  exact (not_lt_of_ge zero_le) (hw 0)

end Proofs.N61
