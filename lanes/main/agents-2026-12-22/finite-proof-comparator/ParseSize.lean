import LogicUnity.CrossRepo.PointerCoverNormalOrder
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.BOPath.Above.Product
namespace ParseSize
def t0 : Mixed := (Mixed.move Mixed.seed Mixed.seed 2 ![Mixed.seed, (Mixed.raise Mixed.seed)] [1, 0])
def t1 : Mixed := (Mixed.move Mixed.seed Mixed.seed 1 ![(Mixed.move Mixed.seed Mixed.seed 0 Fin.elim0 [])] [0, 1])
def t2 : Mixed := (Mixed.move Mixed.seed Mixed.seed 2 ![Mixed.seed, Mixed.seed] [1, 1, 0])
def t3 : Mixed := (Mixed.move Mixed.seed Mixed.seed 1 ![Mixed.seed] [0, 0, 1])
def t4 : Mixed := (Mixed.move Mixed.seed Mixed.seed 2 ![Mixed.seed, Mixed.seed] [0, 0])
def t5 : Mixed := (Mixed.move Mixed.seed Mixed.seed 1 ![(Mixed.move Mixed.seed (Mixed.raise Mixed.seed) 0 Fin.elim0 [])] [0])
def t6 : Mixed := (Mixed.move Mixed.seed Mixed.seed 2 ![Mixed.seed, Mixed.seed] [0, 0, 1])
def t7 : Mixed := (Mixed.move Mixed.seed Mixed.seed 2 ![Mixed.seed, (Mixed.raise Mixed.seed)] [0])
def t8 : Mixed := (Mixed.move Mixed.seed Mixed.seed 3 ![Mixed.seed, Mixed.seed, Mixed.seed] [1, 3])
def t9 : Mixed := (Mixed.move (Mixed.raise (Mixed.raise (Mixed.raise (Mixed.raise Mixed.seed)))) (Mixed.raise Mixed.seed) 0 Fin.elim0 [])
def t10 : Mixed := (Mixed.move Mixed.seed Mixed.seed 2 ![(Mixed.raise Mixed.seed), (Mixed.raise Mixed.seed)] [])
def t11 : Mixed := (Mixed.raise (Mixed.move Mixed.seed Mixed.seed 2 ![Mixed.seed, Mixed.seed] []))
def msize : Mixed → ℕ
  | .seed => 1
  | .raise t => 1 + msize t
  | .move p q d kids w => 1 + msize p + msize q + (List.ofFn fun i => msize (kids i)).sum + w.length
def fsize : Four → ℕ
  | .atom _ => 1
  | .branch _ x y z => 1 + fsize x + fsize y + fsize z
/-- rows of the tape, size of the printed source, size of the parse, parse ≡ source, 3·rows bound, shape size of the parse -/
def report (t : Mixed) : ℕ × ℕ × ℕ × Bool × Bool × ℕ :=
  let U := t.tape epsStep
  match Parse.decode (epsStep 5) U with
  | some p => (U.length, msize t, msize p, p.cmp t == .eq, decide (msize p ≤ 3 * U.length), fsize p.shape)
  | none => (U.length, msize t, 0, false, false, 0)
#eval report t0
#eval report t1
#eval report t2
#eval report t3
#eval report t4
#eval report t5
#eval report t6
#eval report t7
#eval report t8
#eval report t9
#eval report t10
#eval report t11
end ParseSize
