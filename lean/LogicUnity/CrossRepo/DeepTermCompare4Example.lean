import LogicUnity.CrossRepo.DeepTermCompare4Transfer

/-! Executable checks for `DeepTermCompare4` (EXECUTED, not proofs). -/
namespace LogicUnity.CrossRepo.DeepTermCompare4
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)

open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code) in
/-- A readable rendering of codes. -/
partial def pp : Code → String
  | .zero => "0"
  | .node .zero n .zero => toString n
  | .node e n r =>
    let h := (if n = 1 then s!"ω^{pp e}" else s!"ω^{pp e}·{n}")
    if r matches .zero then h else s!"{h}+{pp r}"
  | .atom L x => "φ(" ++ ", ".intercalate (L.map pp ++ [pp x]) ++ ")"

/-- `bare (d+1)` followed by one node with children `k`. -/
def bn (d : ℕ) (k : Items) : Body := .node (bareB (d+1)) k

/-- Two copy markers: depth 3 with a node (count `ω`), then depth 2 bare. -/
def twoBlocks : Items := .unit .nil (.mark (.mark .nil (bn 2 (.node .nil .nil))) (bareB 2))

/-- The same block repeated: two depth-2 markers with one empty-child node each. -/
def sameBlock : Items := .unit .nil (.mark (.mark .nil (bn 1 .nil)) (bn 1 .nil))

-- φ(ω), φ(ω,0), φ(ω,0,0)
#eval (pp (nf4c (bareUnit 0)), pp (nf4c (bareUnit 1)), pp (nf4c (bareUnit 2)))
#eval (InF4 twoBlocks, pp (nf4c twoBlocks))
#eval (InF4 sameBlock, pp (nf4c sameBlock))
#eval (cmp4 (bareUnit 1) twoBlocks, cmp4 twoBlocks (bareUnit 2), cmp4 sameBlock (bareUnit 1))
-- the copy move `bare 3 ↦ node (bare 2) nil` keeps the value
#eval cmp4 (Term.unit .nil (.mark .nil (bn 1 .nil)) : Items) (bareUnit 2)
-- a copy marker after a node-only marker is outside the fragment (a threshold case)
#eval InF4 (Term.unit .nil (.mark (.mark .nil (.node .nil .nil)) (bareB 2)) : Items)
-- a depth increase is outside the fragment
#eval InF4 (Term.unit .nil (.mark (.mark .nil (bareB 1)) (bareB 2)) : Items)

end LogicUnity.CrossRepo.DeepTermCompare4
