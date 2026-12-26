-- Origin: logic-lineages, module Proofs.N61.CoreBridge; 21 of 58 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N27.Presents
import Proofs.N61.CoreExtraction

/-! # CoreBridge

5 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`ordSet_has_orderType`, `canonicalCore`, `canonicalCoreType`, `canonicalCore_orderIso`.
-/

namespace Proofs.N61

open Classical Ordinal OriginalProblems.Patterns Proofs.N27

theorem ordSet_has_orderType (S : Set Ord) [Small.{0} S] :
    ∃ α : Ord, Nonempty (S ≃o Set.Iio α) := by
  let e := equivShrink.{0} S
  let r : Shrink.{0} S → Shrink.{0} S → Prop := fun a b => e.symm a < e.symm b
  haveI : IsWellOrder _ r := RelIso.IsWellOrder.preimage ((· < ·) : S → S → Prop) e.symm
  let f : ((· < ·) : S → S → Prop) ≃r r := ⟨e, by
    intro a b
    change e.symm (e a) < e.symm (e b) ↔ a < b
    rw [e.symm_apply_apply,e.symm_apply_apply]⟩
  exact ⟨Ordinal.type r,⟨OrderIso.ofRelIsoLT (f.trans (Ordinal.enum r).symm)⟩⟩

def canonicalCore (n : ℕ) (additive : Bool) : Set Ord :=
  sourceCore n additive (canon (· ≤ n) additive)

theorem canonicalCore_has_orderType (n : ℕ) (additive : Bool) :
    ∃ α : Ord, Nonempty (canonicalCore n additive ≃o Set.Iio α) := by
  haveI : Countable (canonicalCore n additive) := sourceCore_countable _ _ _
  exact ordSet_has_orderType _

noncomputable def canonicalCoreType (n : ℕ) (additive : Bool) : Ord :=
  (canonicalCore_has_orderType n additive).choose

theorem canonicalCore_orderIso (n : ℕ) (additive : Bool) :
    Nonempty (canonicalCore n additive ≃o Set.Iio (canonicalCoreType n additive)) :=
  (canonicalCore_has_orderType n additive).choose_spec

end Proofs.N61
