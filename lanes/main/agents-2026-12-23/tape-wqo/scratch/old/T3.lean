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

/-- A row over the first ε-number with the letter `ω`. -/
def lowT : Tr := .row .opn (.leaf (Product.advance atomRows) 0) .eps (.sm .eps [nodeRow 3 4] 1)

def g (s : Tr) := (guessT 60 (s.rows.length+1) s.rows).map fun t => (isTr s.rows t,s.le t,t.le s)
#eval g bigT

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
