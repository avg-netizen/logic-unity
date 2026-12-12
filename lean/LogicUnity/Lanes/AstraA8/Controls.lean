import LogicUnity.Lanes.AstraA8.Gap
import LogicUnity.Lanes.AstraA8.Blocks
import LogicUnity.Lanes.AstraA8.Deletion

/-! Literal controls. All positive ranks below concern the ordinary raw
calculus. Each negative coloring test concerns just the sufficient criterion. -/
namespace LogicUnity.Lanes.AstraA8.Controls
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves

def pairPrefix : Pat := base++[nodeRow 0 3,nodeRow 0 4,([3,4,5,6],1),nodeRow 0 6]
def pairJump : Pat := pairPrefix++[([3,4,5,6,7,8],2)]

example : ¬Colored pairJump := by decide
example : rawStep pairJump 0=some (pairPrefix++[([5,6,7,8],1)]) := by decide

theorem pair_jump_ranked : Ranked pairJump := by
  unfold pairJump
  apply top_ranked (C:=fun _=>true) (valid_iff_syntax.mpr (by decide))
    (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) (by decide) _ (by intros; rfl)
  exact fits_of_copy (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)

/-- A limit opening can duplicate the entire uncolorable block. -/
theorem repeated_jump_ranked : Ranked (pairJump++[nodeRow 3 8]) := by
  exact limit_three (i:=8) (j:=9) (valid_iff_syntax.mpr (by decide))
    (valid_iff_syntax.mpr (by decide)) (by decide) pair_jump_ranked

def limitPrefix : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 3 5,nodeRow 0 6,nodeRow 0 7]
def limitJump : Pat := limitPrefix++[([3,5,6,7,8,9],3)]
example : ¬Colored limitJump := by decide
example : rawStep limitJump 0=some (limitPrefix++[nodeRow 7 8]) := by decide

theorem limit_jump_ranked : Ranked limitJump := by
  unfold limitJump
  apply top_ranked (C:=fun _=>true) (valid_iff_syntax.mpr (by decide))
    (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) (by decide) _ (by intros; rfl)
  exact fits_of_copy (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)

/-- The outer /2 copies an inner /2, moving both arguments.
The second argument moves 4 → 8. Both are inactive. -/
def nestedPrefix : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 0 6,
  ([3,4,5,6,7,8],2),nodeRow 0 8]
def nested : Pat := nestedPrefix++[([3,4,5,8,9,10],2)]

example : rawStep nested 0=some (nestedPrefix++[nodeRow 0 9,nodeRow 0 10,
    ([5,8,9,10,11,12],2)]) := by decide

theorem nested_ranked : Ranked (nested++[nodeRow 5 10]) := colored_ranked (by decide)

#print axioms pair_jump_ranked
#print axioms repeated_jump_ranked
#print axioms limit_jump_ranked
#print axioms nested_ranked
end LogicUnity.Lanes.AstraA8.Controls

namespace LogicUnity.Lanes.AstraA8.Controls
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves

/-- Both old names land strictly above c. The resulting pair is itself
copyable, and its suffix contains a limit row. -/
def bothPrefix : Pat := pairPrefix++[nodeRow 0 7,nodeRow 7 8]
def bothJump : Pat := bothPrefix++[([3,4,5,6,7,8,9,10],4)]
example : ¬Colored bothJump := by decide
example : rawStep bothJump 0=some (bothPrefix++[([7,8,9,10],1)]) := by decide
example : rawStep (bothPrefix++[([7,8,9,10],1)]) 0=
    some (bothPrefix++[nodeRow 8 9]) := by decide

theorem both_jump_ranked : Ranked bothJump := by
  unfold bothJump
  apply top_ranked (C:=fun _=>true) (valid_iff_syntax.mpr (by decide))
    (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) (by decide) _ (by intros; rfl)
  exact fits_of_copy (valid_iff_syntax.mpr (by decide)) (by decide) (by decide)

#print axioms both_jump_ranked
end LogicUnity.Lanes.AstraA8.Controls
