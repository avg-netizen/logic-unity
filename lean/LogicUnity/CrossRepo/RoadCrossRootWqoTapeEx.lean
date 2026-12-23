import LogicUnity.CrossRepo.RoadCrossRootWqoForce
import LogicUnity.CrossRepo.RoadCrossRootWqoPick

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

/-- `cov` puts such pairs together: its value at two tapes is the same for all their trees. -/
theorem cov_apart {s t : Tr} (h : Apart s t) : cov s.rows t.rows = true ∧ cov t.rows s.rows = true := by
  obtain ⟨e,a,_⟩ := h
  rw [← e]
  exact ⟨(cov_refl_iff _).mpr ⟨s,rfl,a⟩,(cov_refl_iff _).mpr ⟨s,rfl,a⟩⟩

theorem cov_value {s t : Tr} {b : Bool} (h : (s.desc.bind fun D => t.desc.map fun E =>
    (treeW D).le (treeW E)) = some b) : cov s.rows t.rows = b := by
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨E,hE,h⟩ := Option.map_eq_some_iff.mp h
  rw [cov_trees hD hE,h]

/-- **Not the order of the ranks**: `letT` has a smaller rank than `nestT` and is not covered. -/
theorem cov_not_ranks : cov letT.rows nestT.rows = false ∧
    (letT.desc.bind fun D => nestT.desc.map fun E => cmpG D E) = some .lt :=
  ⟨cov_value (by decide +kernel),order.2⟩

/-- **The embedding of trees is not kept**: `letT` embeds in `bigT` and is not covered. -/
theorem cov_not_trees : letT.le bigT = true ∧ cov letT.rows bigT.rows = false :=
  ⟨by decide +kernel,cov_value (by decide +kernel)⟩

/-- `cov` covers more in other places: these two tapes have the same rank. -/
theorem trees_not_cov : cov mixT.rows rowOne.rows = true ∧ mixT.le rowOne = false :=
  ⟨cov_value (by decide +kernel),by decide +kernel⟩

/-- Covered pairs. -/
theorem cov_examples : cov mixT.rows letT.rows = true ∧ cov mixT.rows nestT.rows = true ∧
    cov mixT.rows bigT.rows = true := ⟨cov_value (by decide +kernel),cov_value (by decide +kernel),
      cov_value (by decide +kernel)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
