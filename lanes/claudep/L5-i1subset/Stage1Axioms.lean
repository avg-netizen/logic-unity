import Proofs.Dec12.I1.RawPointerAccessible

/-! Stage 1 check (the 4-module cone of `pointer_words_accessible`).
Run from `logic-lineages/lean` with `lake env lean <this file>` after
`lake build Proofs.Dec12.I1.RawPointerAccessible`. -/
open LogicUnity.CrossRepo RawCallOrder RawPointerWords RawPointerAccessible

example : ∀ w, Allowed w → Acc (StepR step) w := pointer_words_accessible

#print axioms pointer_words_accessible
