import LogicUnity.CrossRepo.DeepTermCompare2

/-! Executable checks of the marker-body fragment. `cmp2_spec` turns every `cmp2`
output on fragment terms into a statement about `Term.eval.val`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare2Example

open LogicUnity.CrossRepo.DeepItems (Term Items Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare2

/-- A node-only body of value `v`: `nil` (0), `node nil nil` (1), `node nil (node nil nil)` (ω). -/
def b0 : Body := .nil
def b1 : Body := .node .nil .nil
def bω : Body := .node .nil (.node .nil .nil)
def bωω : Body := .node .nil (.node .nil (.node .nil .nil))

/-- `unit x (mark nil b)`. -/
def mk (x : Items) (b : Body) : Items := .unit x (.mark .nil b)

/-- One further node after the marker. -/
def mkN (x : Items) (b : Body) : Items := .unit x (.node (.mark .nil b) .nil)

def i1 : Items := .node .nil .nil

-- Normal forms (finitary Veblen codes). Output: `mk nil b0` = φ(1,0) = ε₀
-- (`Delta (action 0) 0 = Hier (action 0) 1 0`), `mk nil b1` = φ(ω,0), `mk nil bω` = φ(ω^ω,0),
-- `mk nil bωω` = φ(ω^ω^ω,0), `mkN nil b1` = φ(ω,ω), `mk (mk nil b1) b1` = φ(ω,1).
#eval (nf2 (mk .nil b0), nf2 (mk .nil b1))
#eval (nf2 (mk .nil bω), nf2 (mk .nil bωω))
#eval (nf2 (mkN .nil b1), nf2 (mk (mk .nil b1) b1))

-- All in the fragment; the node-only `InF` fragment does not contain them.
#eval [mk .nil b0, mk .nil b1, mk .nil bω, mkN .nil b1, mk (mk .nil b1) b1].map InF2
#eval [mk .nil b0, mk .nil b1].map LogicUnity.CrossRepo.DeepTermCompare.InF

-- Comparisons. Expected: lt, gt, lt, lt, lt, eq.
#eval [cmp2 (mk .nil b1) (mk .nil bω), cmp2 (mk .nil bω) (mk .nil b1),
  cmp2 (mk .nil b1) (mkN .nil b1), cmp2 (mk .nil b1) (mk (mk .nil b1) b1),
  cmp2 (mk .nil b0) (mk .nil b1), cmp2 (mk i1 b1) (mk i1 b1)]

-- Outside the fragment: a marker after a nonempty forest.
#eval cmp2? (Term.unit .nil (.mark (.node .nil .nil) .nil) : Items) (mk .nil b1)

end LogicUnity.CrossRepo.DeepTermCompare2Example
