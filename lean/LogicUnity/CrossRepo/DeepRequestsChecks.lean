import LogicUnity.CrossRepo.DeepRequestsEncoding
import LogicUnity.CrossRepo.ParamChildBlockCofinality

/-! Finite checks of the A-R994 reading (`code/i1_deep_requests.py`, Part 1) in Lean:
the literal rows of `ParamChildBlock.block` and of `ParamChildBlockCofinality.tape i n`
are the encoded rows of request-grammar terms under the owner (3,4).

Every statement here is a closed computation checked by `decide` (no `native_decide`). -/
namespace LogicUnity.CrossRepo.DeepRequests.Checks
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.DeepRequests
open LogicUnity.Lanes.AstraA3 (Zone bare)

private abbrev Old := LogicUnity.Lanes.AstraA3.Term

/-- The children of a node, as an Items list (zones without units give the empty list). -/
def ofUnder : {z : Zone} → Term z.under → Items
  | .roots, _ => .nil
  | .kids, k => k
  | .items, k => k
  | .forest, k => k
  | .body, k => k

/-- Below depth 2 every ordinary node becomes a request of the outermost frame. -/
def trAny : Old z → Term z
  | .nil => .nil
  | .node i k => .req 0 (trAny i) (ofUnder (trAny k))
  | .unit i l => .unit (trAny i) (trAny l)
  | .mark l b => .mark (trAny l) (trAny b)
  | .copy b => .copy (trAny b) .nil

/-- Depth-2 nodes become copy heads, their children translated by `trAny`. -/
def trBody : Old z → Body
  | .node i k => .copy (trBody i) (ofUnder (trAny k))
  | _ => .nil

/-- Roots become markers after `kf`. -/
def trForest : Old z → Forest
  | .node r k => .mark (trForest r) (trBody k)
  | _ => .kf

/-- The owner (3,4): row 4 is `nodeRow 3 4`, after `nodeRow 0 3`. -/
def owner34 : Owner := ⟨[nodeRow 0 3],3,[],none,le_rfl,by decide,by simp⟩

/-- The term read at the owner (3,4) for `n` copies of the child block `i`. -/
def reading (i : Old .roots) (n : ℕ) : Items := Term.rep (fun j => .unit j (trForest i)) n .nil

/-- `K'` and the block term of A-R994 section 1. -/
def K' : Items := .unit .nil (.mark .nil (.copy .nil (.node .nil .nil)))
def blockTerm : Items := .unit .nil (.mark .kf (.copy .nil K'))

set_option maxRecDepth 8192 in
theorem block_rows : owner34.cursor.read blockTerm = ParamChildBlock.block := by decide

/-- The literal shapes of Part 1 of the script (a selection). -/
def leaf : Old .roots := .node .nil .nil
def depth3 : Old .roots := .node .nil (.node .nil (.node .nil .nil))
def depth4 : Old .roots := .node .nil (.node .nil (.node .nil (.node .nil .nil)))
def twoKids : Old .roots := .node .nil (.node .nil (.node (.node .nil .nil) .nil))
def unitUnderReq : Old .roots :=
  .node .nil (.node .nil (.node .nil (.unit .nil (.mark .nil (bare 1)))))
def flatPlusLeaf : Old .roots :=
  .node (.node .nil .nil) (.node .nil (.unit .nil (.mark .nil (bare 1))))

set_option maxRecDepth 8192 in
theorem tape_flat_one (n : Fin 3) :
    ParamChildBlockCofinality.tape (LogicUnity.Lanes.AstraA3.flatTerm 1) (n+1) =
      owner34.cursor.read (reading (LogicUnity.Lanes.AstraA3.flatTerm 1) (n+1)) := by
  revert n; decide

set_option maxRecDepth 8192 in
theorem tape_flat_two (n : Fin 3) :
    ParamChildBlockCofinality.tape (LogicUnity.Lanes.AstraA3.flatTerm 2) (n+1) =
      owner34.cursor.read (reading (LogicUnity.Lanes.AstraA3.flatTerm 2) (n+1)) := by
  revert n; decide

set_option maxRecDepth 8192 in
theorem tape_shapes (n : Fin 3) :
    ∀ i ∈ [leaf,depth3,depth4,twoKids,unitUnderReq,flatPlusLeaf],
      ParamChildBlockCofinality.tape i (n+1) = owner34.cursor.read (reading i (n+1)) := by
  revert n; decide

end LogicUnity.CrossRepo.DeepRequests.Checks

#print axioms LogicUnity.CrossRepo.DeepRequests.Checks.block_rows
#print axioms LogicUnity.CrossRepo.DeepRequests.Checks.tape_shapes
