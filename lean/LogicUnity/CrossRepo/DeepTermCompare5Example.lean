import LogicUnity.CrossRepo.DeepTermCompare5Cofinal
import LogicUnity.CrossRepo.DeepTermCompare4Example

/-! Executable checks for `DeepTermCompare5` (EXECUTED, not proofs). Terms from the call
tree of `bareUnit 0` that `InF4` rejects. -/
namespace LogicUnity.CrossRepo.DeepTermCompare5
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare4 (pp bareB bareUnit nf4c InF4)

/-- The copy forest `mark nil (bare 1)`. -/
def cf : Forest := .mark .nil (bareB 1)

/-- A `Delta` marker with body value `ω^0 = 1` after the copy forest. -/
def t1 : Items := .unit .nil (.mark cf (.node .nil .nil))
/-- An empty-body marker after the copy forest (a pending run of length 1). -/
def t2 : Items := .unit .nil (.mark cf .nil)
/-- Its `mark0` move: a forest node after the copy forest (owner `nil`). -/
def t3 : Items := .unit .nil (.node cf .nil)
/-- Two empty-body markers (pending run of length 2), and three. -/
def t4 : Items := .unit .nil (.mark (.mark cf .nil) .nil)
def t5 : Items := .unit .nil (.mark (.mark (.mark cf .nil) .nil) .nil)
/-- The copy move of `bareUnit 0`: body `node nil nil` (a `Delta` body) after `nil`. -/
def t0 : Items := .unit .nil (.mark .nil (.node .nil .nil))

-- in InF4? (expected: false for t1..t5)
#eval [InF4 t1, InF4 t2, InF4 t3, InF4 t4, InF4 t5]
-- in InF5? (expected: all true)
#eval [InF5 t1, InF5 t2, InF5 t3, InF5 t4, InF5 t5, InF5 (bareUnit 0), InF5 (bareUnit 2)]
#eval [pp (nf5c (bareUnit 0)), pp (nf5c t0), pp (nf5c t2), pp (nf5c t3), pp (nf5c t4), pp (nf5c t5),
  pp (nf5c t1)]
-- the `mark0` move keeps the value: expected `eq`
#eval cmp5 t2 t3
-- the copy move `bare 1 ↦ node nil nil` keeps the value: expected `eq`
#eval cmp5 (bareUnit 0) t0
-- the pending runs increase: expected `lt, lt`
#eval (cmp5 t2 t4, cmp5 t4 t5)
-- InF4 and InF5 agree on InF4 terms
#eval (pp (nf4c (bareUnit 1)), pp (nf5c (bareUnit 1)))

end LogicUnity.CrossRepo.DeepTermCompare5
