import LogicUnity.CrossRepo.DeepRequestsRank
import LogicUnity.CrossRepo.DeepRequestsChecks
import LogicUnity.CrossRepo.BOGainLimit

/-! `block` as a root term of the request grammar, its limit in the grammar against
the literal `ParamChildBlock.block_E`, and gain 2 as the value of `block` under any
lawful valuation. -/
namespace LogicUnity.CrossRepo.DeepRequests.Block
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.DeepRequests LogicUnity.CrossRepo.DeepRequests.Checks
open LogicUnity.Lanes.AstraA3 (emptyRegs)

/-- The stem rows `nodeRow 0 3, nodeRow 3 4` as two root-level nodes over `blockTerm`. -/
def blockRoot : Roots := .node .nil (.node .nil blockTerm)

set_option maxRecDepth 8192 in
theorem blockRoot_rows : blockRoot.rows = ParamChildBlock.block := by decide

theorem blockRoot_ok : blockRoot.Ok Top 0 := by
  simp [blockRoot,blockTerm,K',Term.Ok]

/-- The children of `block` in the grammar: the last leaf under the inner copy head
repeats that head `2^m` times. -/
def child (m : ℕ) : Roots :=
  .node .nil (.node .nil (.unit .nil (.mark .kf (.copy .nil
    (.unit .nil (.mark .nil (Term.rep (fun x => .copy x .nil) (2^m) .nil)))))))

theorem block_lim : Term.Lim blockRoot child :=
  .node (.node (.unit (.mark (.deep (.unit (.mark (.copyLeaf .nil .nil)))))))

theorem rows_eq (t : Roots) : t.rows = Cursor.root.read t := by
  simp [Term.rows,Cursor.root,Cursor.read,Cursor.extra,Cursor.start,Cursor.front,base]

/-- The grammar's limit rule reproduces the literal `E` children of `block`: they are the
tapes `ParamChildBlock.read (flatTerm (2^m))` of `block_E`. -/
theorem child_rows (m : ℕ) :
    (child m).rows = ParamChildBlock.read (LogicUnity.Lanes.AstraA3.flatTerm (2^m)) := by
  have h := (block_lim.raw Cursor.root (by
    refine ⟨?_,by simp [Cursor.root]⟩
    simp [LogicUnity.Lanes.AstraA3.Regs.All,Cursor.root,emptyRegs,Cursor.start,Cursor.front,base])).2 m
  rw [← rows_eq,← rows_eq,blockRoot_rows,ParamChildBlock.block_E] at h
  exact (Option.some.inj h).symm

/-- **Gain 2 is the value of `block` under any lawful valuation.** -/
theorem gain_two {V : Roots → Ordinal.{0}} (hV : Lawful V) :
    BOCutSeries.gain 2 = V blockRoot := by
  have h := blockRoot.rank hV blockRoot_ok
  rw [blockRoot_rows] at h
  exact hasRankRaw_unique (BOGainLimit.compact_rank 1) (rank_of_moves ParamChildBlock.opening h)

end LogicUnity.CrossRepo.DeepRequests.Block

#print axioms LogicUnity.CrossRepo.DeepRequests.Block.blockRoot_rows
#print axioms LogicUnity.CrossRepo.DeepRequests.Block.child_rows
#print axioms LogicUnity.CrossRepo.DeepRequests.Block.gain_two
