import LogicUnity.CrossRepo.RoadCrossRootOpsLiftMap
/-!
# CROSS-ROOT: the gap statement for finite ordered trees

A finite ordered tree is given by the depths `e` of its rows from row 2 on (`Gr`); the label `l r` of row `r` belongs to the edge from the parent of `r` to `r`.
* **`GapThm`**: in every infinite sequence of such trees with labels in `ℕ ∪ {⊤}` an earlier one maps into a later one by an increasing map of the rows that sends row 2 to row 2 and the parent of `r` to an ancestor of the image of `r`, so that all edges between them have a label of at least `l r`. This is a **definition, not a theorem**; it is proved later, `gap_thm` in `WqoGapMap`.
* `GapLaw`: the same only for trees with the laws of the tapes (`Tl`); `GapThm` implies it (`gap_law`).
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
/-- **The gap theorem for finite ordered trees with edges labelled in `ℕ ∪ {⊤}`, as a statement.** -/
def GapThm : Prop := ∀ (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → ℕ∞) (n : ℕ → ℕ), (∀ i, Gr (e i) (n i)) → ∃ i j f, i < j ∧ UMap (e i) (l i) (n i) (e j) (l j) (n j) f
/-- The label `M` is read as `⊤`. -/
def tp (M : ℕ) (l : ℕ → ℕ) (r : ℕ) : ℕ∞ := if l r = M then ⊤ else (l r : ℕ∞)
/-- The laws of the tapes for a tree with labels up to `M`. -/
structure Tl (e l : ℕ → ℕ) (n M : ℕ) : Prop where
  two : 2 ≤ n
  gr : Gr e n
  std : SL e l n
  up : SU e l n
  rt : Rt e l n
  top : ∀ r, 3 ≤ r → r ≤ n → l r ≤ M
  rise : ∀ p c, 3 ≤ p → c ≤ n → Par e p c → l p < l c → l p = 0 ∨ l c = M
/-- **The gap statement for the trees with the laws of the tapes.** -/
def GapLaw : Prop := ∀ (e l : ℕ → ℕ → ℕ) (n M : ℕ → ℕ), (∀ i, Tl (e i) (l i) (n i) (M i)) →
  ∃ i j f, i < j ∧ UMap (e i) (tp (M i) (l i)) (n i) (e j) (tp (M j) (l j)) (n j) f
theorem gap_law (H : GapThm) : GapLaw := fun e l n M T => H e (fun i => tp (M i) (l i)) n fun i => (T i).gr
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest.gap_law
