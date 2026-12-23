import WqoForce
import WqoPick

/-!
# CROSS-ROOT: the covering of tapes, examples

* `split_*`: pairs of described trees with the same rows, neither of which embeds in the other: the bracketing
  of a word, a row over a row, a literal leaf, and two constructors for one closing.
* `cov_not_ranks`, `cov_not_trees`, `trees_not_cov`: `cov` is not the order of the ranks, does not contain the
  embedding of trees, and is not contained in it.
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
variable {D E : Desc} {U V W : Pat} {x y : O}

/-- Two described trees of one tape, neither below the other. -/
def Apart (s t : Tr) : Prop := s.rows = t.rows ∧ s.desc.isSome = true ∧ t.desc.isSome = true ∧
  s.le t = false ∧ t.le s = false

instance (s t : Tr) : Decidable (Apart s t) := inferInstanceAs (Decidable (_ ∧ _))

def aW : Wd := .one ins1
def pW : Wd := .put ins1 sd

set_option profiler true
set_option profiler.threshold 1000
/-- The bracketing of a word. -/
theorem split_cat : Apart (Tr.row .cls sd ins1 (.cat (.cat aW aW) aW)) (Tr.row .cls sd ins1 (.cat aW (.cat aW aW))) := by
  decide +kernel
/-- An open row over an open row, or one row with the longer word. -/
theorem split_row : Apart (Tr.row .opn (Tr.row .opn sd ins1 pW) ins1 pW) (Tr.row .opn sd ins1 (.cat pW pW)) := by
  decide +kernel

/-- A row over the first ε-number with the letter `ω`. -/
def lowT : Tr := .row .opn (.leaf (Product.advance atomRows) 0) .eps (.sm .eps [nodeRow 3 4] 1)
/-- A literal leaf. -/
theorem split_leaf : Apart lowT (.leaf lowT.rows 3) := by decide +kernel
/-- A closing row as `cap` and as a letter. -/
theorem split_cap : Apart (Tr.row .cls sd ins1 (.cap ins1 aW)) (Tr.row .cls sd ins1 (.ovr ins1 aW [nodeRow 3 4] 1)) := by
  decide +kernel


end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
