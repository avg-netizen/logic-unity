import LogicUnity.Lanes.AstraA8.HistoryReadPrefixTransfer
import LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebtExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.ReadPrefixTransferExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₃ P₄ P₅ P₆ P₇ P₈ P₉)
open CleanMatchedDebtExample (tag)
set_option maxHeartbeats 1000000

def other₇ := P₆++[nodeRow 3 7]
def other₈ := other₇++[nodeRow 0 8]
def other := other₈++[nodeRow 0 9]
def common : Pat := [nodeRow 5 10,nodeRow 8 11]

local macro "syntax_tape" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide⟩)
local macro "add_node" u:term : tactic =>
  `(tactic| exact Real.cons Unbounded.policy $u (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) (by syntax_tape))
local macro "keep_node" u:term : tactic =>
  `(tactic| exact Real.extend Unbounded.policy $u
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by syntax_tape))

private theorem twoWorlds : Unbounded.Real [8,5,4,3] P₉ ∧ Unbounded.Real [8,5,4,3] other := by
  have a : Unbounded.Real [] base := ⟨by decide,
    (ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have b : Unbounded.Real [3] P₃ := by add_node a
  have c : Unbounded.Real [4,3] P₄ := by add_node b
  have d : Unbounded.Real [5,4,3] P₅ := by add_node c
  have e : Unbounded.Real [5,4,3] P₆ := by keep_node d
  have h₇ : Unbounded.Real [5,4,3] P₇ := by keep_node e
  have k₇ : Unbounded.Real [5,4,3] other₇ := by keep_node e
  have h₈ : Unbounded.Real [8,5,4,3] P₈ := by add_node h₇
  have k₈ : Unbounded.Real [8,5,4,3] other₈ := by add_node k₇
  exact ⟨by keep_node h₈,by keep_node k₈⟩

/-- A literal matched prefix stops at the second donor when the
Fresh save is missing. Paying that save exposes a different
third donor, not a reason to discard the first two copies. -/
theorem distinct_prefix_boundaries :
    RelativePrefixTest [5,4,3] P₉ other [] tag id 1 ∧
    ¬RelativePrefixTest [5,4,3] P₉ other [] tag id 2 ∧
    RelativePrefixTest [8,5,4,3] P₉ other [] tag id 2 ∧
    ¬RelativePrefixTest [8,5,4,3] P₉ other [] tag id 3 ∧
    M (P₉++[tag])=some (P₉++common++[nodeRow 0 12]) ∧
    M (other++[tag])=some (other++common++[nodeRow 5 12]) ∧
    Unbounded.Real [8,5,4,3] (P₉++common) ∧ Unbounded.Real [8,5,4,3] (other++common) := by
  have a : Unbounded.Real [8,5,4,3] (P₉++[nodeRow 5 10]) := by keep_node twoWorlds.1
  have b : Unbounded.Real [8,5,4,3] (other++[nodeRow 5 10]) := by keep_node twoWorlds.2
  have c : Unbounded.Real [8,5,4,3] (P₉++[nodeRow 5 10]++[nodeRow 8 11]) := by keep_node a
  have d : Unbounded.Real [8,5,4,3] (other++[nodeRow 5 10]++[nodeRow 8 11]) := by keep_node b
  exact ⟨by unfold RelativePrefixTest;decide,by unfold RelativePrefixTest;decide,
    by unfold RelativePrefixTest;decide,by unfold RelativePrefixTest;decide,
    by decide,by decide,c,d⟩

#print axioms distinct_prefix_boundaries
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.ReadPrefixTransferExample
