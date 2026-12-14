import LogicUnity.CrossRepo.DeepTermCompare3Cofinal
import LogicUnity.CrossRepo.DeepTermCompare3Copy

/-! Executable checks of the threshold fragment `InF3`. By `nfp3_spec` and `cmp3_spec`,
each output below is a statement about `Term.eval.val`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare3Example

open LogicUnity.CrossRepo.DeepItems (Term Items Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare3

/-- The two forests of the Gemini memo (A-R995 addendum), under `unit nil`. -/
def gA : Items := .unit .nil (.mark (.mark (.node .nil .nil) .nil) .nil)
def gB : Items := .unit .nil (.mark (.node (.mark .nil .nil) .nil) .nil)

-- Expected: gA = φ(2,0) = ζ₀ and gB = φ(2,ω) (atom [2] ω). Both are outside InF2.
#eval (nf3 gA, nf3 gB)
#eval ([gA, gB].map InF3, [gA, gB].map LogicUnity.CrossRepo.DeepTermCompare2.InF2)
#eval cmp3 gA gB

/-- A forest whose node has children of value `ζ₀`, then one marker, then one row:
`Tf 2 ζ₀ 0` at 0, the next `ζ` after `ζ₀`: φ(2,1). -/
def z0 : Items := .unit .nil (.mark (.mark .nil .nil) .nil)
def thr : Items := .unit .nil (.node (.mark (.node .nil z0) .nil) .nil)
-- Without the threshold the value would be φ(2,0) = ζ₀; expected φ(2,1).
#eval (nf3 z0, nf3 thr)

-- The family `pend`: φ(ω,0), φ(φ(ω,0),0), φ(φ(φ(ω,0),0),0). Comparisons: lt, gt, lt.
#eval (nf3 (pend 1), nf3 (pend 2), nf3 (pend 3))
#eval [cmp3 (pend 2) (pend 3), cmp3 (pend 3) (pend 2), cmp3 thr gB]

/-- A marker with body value 1 after a forest with a node of children `ζ₀`:
`Tf ω ζ₀ 0` at 0, i.e. φ(ω,0) (the threshold does not bind). -/
def lim1 : Items := .unit .nil (.mark (.node .nil z0) (.node .nil .nil))
#eval nf3 lim1

-- The markLeaf limit of `mark nil (node nil nil)` has terms `mark (mark … ) nil`:
-- markers after markers, in InF3 but not in InF2.
def leafStep : Items := .unit .nil (.mark (.mark .nil .nil) .nil)
#eval (InF3 leafStep, LogicUnity.CrossRepo.DeepTermCompare2.InF2 leafStep)

-- The bare copy head `copy nil nil` at a unit (`bare1_val`): after `nil` at 0 it is
-- φ(ω,0); after `node nil z0` (state `Tf 1 0 ζ₀`) at `z0` (= ζ₀) it is the least
-- common fixed point of φ_j, j < 1 + ω^ω^ζ₀ = ζ₀, above ζ₀: φ(ζ₀, 0). Expected codes:
-- atom [ω] 0 and atom [atom [2] 0] 0.
#eval ((nfp3 (Term.nil : Forest)).2.mark (LogicUnity.CrossRepo.FiniteArityVeblenCode.power
  (nf3 (Term.nil : Items)))).apply (nf3 (Term.nil : Items))
#eval ((nfp3 (Term.node .nil z0 : Forest)).2.mark (LogicUnity.CrossRepo.FiniteArityVeblenCode.power
  (nf3 z0))).apply (nf3 z0)

end LogicUnity.CrossRepo.DeepTermCompare3Example
