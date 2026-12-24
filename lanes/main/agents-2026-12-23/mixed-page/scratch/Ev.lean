import LogicUnity.CrossRepo.RoadCrossRootMainStage2b
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
/-! Numbers of rows of Mixed tapes (base ε) and of their canonical tapes, for small legal terms: (term number, rows, rows of the canonical tape). -/
def len (p : Mixed) : ℕ := (p.tape epsStep).length
def mv (p q : Mixed) (ks : List Mixed) (w : List ℕ) : Mixed := .move p q ks.length (fun i => ks[i]) w
def s : Mixed := .seed
def l1 : List Mixed := [s, .raise s, mv s s [] [], mv s s [s] [0], mv s s [] [3], .raise (mv s s [] []), mv s s [s] [0,0], mv s s [s] [0,1,0]]
def l2 : List Mixed := l1 ++ (l1.flatMap fun p => l1.flatMap fun q => [mv p q [] [], mv p q [q] [0], mv p q [p,q] [0,1], mv p q [p,q] [1,0], .raise (mv p q [p] [0])])
#eval l1.map fun p => (decide (Mixed.ok p), len p, len (Mixed.Normal.canonical p))
#eval ((l2.filter fun p => Mixed.ok p && decide (len p < len (Mixed.Normal.canonical p))).take 4).map fun p => (len p, len (Mixed.Normal.canonical p))
#eval ((l2.filter fun p => Mixed.ok p && decide (len (Mixed.Normal.canonical p) < len p)).length, (l2.filter fun p => Mixed.ok p && decide (len p < len (Mixed.Normal.canonical p))).length, (l2.filter Mixed.ok).length)
