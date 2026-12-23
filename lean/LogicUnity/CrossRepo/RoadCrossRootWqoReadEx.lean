import LogicUnity.CrossRepo.RoadCrossRootWqoForm
import LogicUnity.CrossRepo.RoadCrossRootWqoTapeEx

/-!
# CROSS-ROOT: checked pairs for each rewriting

Each pair: two different described trees with the same rows (`Twin`).
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

/-- Two described trees of one tape. -/
def Twin (s t : Tr) : Prop := s.rows = t.rows ∧ s.desc.isSome = true ∧ t.desc.isSome = true

instance (s t : Tr) : Decidable (Twin s t) := inferInstanceAs (Decidable (_ ∧ _))

/-- `assoc`. -/
theorem twin_cat : Twin (.row .cls sd ins1 (.cat (.cat aW aW) aW)) (.row .cls sd ins1 (.cat aW (.cat aW aW))) := by decide +kernel
/-- `ovov`: a closing with one row twice, or the letter with both rows. -/
theorem twin_ovov : Twin (.row .cls sd ins1 (.cap ins1 (.cap ins1 aW)))
    (.row .cls sd ins1 (.ovr ins1 aW [nodeRow 3 4,nodeRow 3 5] 2)) := by decide +kernel
/-- `cap` and `inn` as placed letters. -/
theorem twin_cap : Twin (.row .cls sd ins1 (.cap ins1 aW)) (.row .cls sd ins1 (.ovr ins1 aW [nodeRow 3 4] 1)) := by decide +kernel
theorem twin_inn : Twin (.row .cls sd ins1 (.inn ins1 aW))
    (.row .cls sd ins1 (.ovr ins1 aW [nodeRow 3 4,nodeRow 4 5] 2)) := by decide +kernel
/-- A closed word over one step is a step with a letter. -/
theorem twin_letter : Twin (.row .cls sd ins1 (.cap ins1 aW)) (.row .cls sd ins1 (.sm ins1 [nodeRow 3 4] 1)) := by decide +kernel
/-- The empty letter. -/
theorem twin_empty : Twin (.row .cls sd ins1 aW) (.row .cls sd ins1 (.sm ins1 [] 1)) := by decide +kernel
/-- `ptr` as rows to a cut. -/
theorem twin_ptr : Twin (.row .cls sd ins1 (.ptr ins1 aW aW))
    (.row .cls sd ins1 (.mk ins1 (.cap ins1 (.cat aW aW)) [.c] 0)) := by decide +kernel
/-- `mkmk`: rows to the same cut in one group or in two. -/
theorem twin_mk : Twin (.row .cls sd ins1 (.mk ins1 (.mk ins1 (.cap ins1 (.cat aW aW)) [.c] 0) [.s] 0))
    (.row .cls sd ins1 (.mk ins1 (.cap ins1 (.cat aW aW)) [.c] 1)) := by decide +kernel
/-- The marker of a closing is not on the tape; it decides here if the tree is described. -/
theorem marker_free : (Tr.row .cls sd ins1 (.cap ins1 aW)).rows = (Tr.row .cls sd ins1 (.cap .eps aW)).rows ∧
    (Tr.row .cls sd ins1 (.cap ins1 aW)).desc.isSome = true ∧ (Tr.row .cls sd ins1 (.cap .eps aW)).desc.isSome = false := by
  decide +kernel
/-- A closed row, or an open row with the closing in the word. -/
theorem twin_cls : Twin (.row .cls sd ins1 aW) (.row .opn sd ins1 (.cap ins1 aW)) := by decide +kernel
/-- Open rows over each other, or one longer word. -/
theorem twin_row : Twin (.row .opn (.row .opn sd ins1 pW) ins1 pW) (.row .opn sd ins1 (.cat pW pW)) := by decide +kernel
/-- A literal leaf. -/
theorem twin_leaf : Twin lowT (.leaf lowT.rows 3) := by decide +kernel
/-- A `stub` is not the open row over a closed ε-step, and not the inner row. -/
theorem stub_apart : (Tr.stub sd).rows ≠ (Tr.row .opn sd .eps (.cap .eps (.one .eps))).rows ∧
    (Tr.stub sd).rows ≠ (Tr.row .inn sd .eps (.one .eps)).rows := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
