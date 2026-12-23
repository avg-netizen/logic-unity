import F3
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.RawCallOrder
/-! Test on tapes: all pure limit tapes found by walks from the block of `coreBound`; the rank of a pure tape is `score`. -/
def isPu (P : Pat) : Bool := decide (RawNodeProjection.skeleton P = P)
def nxt (P : Pat) : List Pat := (List.range 2).filterMap fun i => (rawStep P i).bind fun Q => if Q.length ≤ 60 then some Q else none
partial def go : ℕ → List Pat → List Pat → List Pat
  | 0, _, all => all
  | k+1, l, all =>
    let new := (l.flatMap nxt).eraseDups.filter fun P => !all.contains P
    go k new (all ++ new)
def omT : Pat := stem ++ [nodeRow 3 4,nodeRow 4 5]
#eval (score omT).1
#eval (Raw.case omT,(List.range 3).map fun n => (rawStep omT n).map fun Q => (Q,isPu Q))
def cases' (P : Pat) := (List.range 12).map fun k => (Raw.case (tie k P),isPu (tie k P),(tie k P).length)
#eval (List.range 3).map fun n => (rawStep omT n).map cases'
def pool : List Pat := go 30 [omT] [omT]
def lims : List Pat := pool.filter fun P => isPu P && decide (Raw.case P = .limit)
def rk (P : Pat) (n : ℕ) : NONote := ((rawStep P n).map score).getD 0
def data : List (NONote × List NONote × Bool) := lims.map fun P => (score P,(List.range 4).map (rk P),(List.range 4).all fun n => ((rawStep P n).map isPu).getD false)
def bachBad := data.flatMap fun x => data.flatMap fun y => (List.range 4).filterMap fun n =>
  let a := x.2.1.getD n 0
  if x.2.2 && y.2.2 && decide (a < y.1) && decide (y.1 < x.1) && !decide (a ≤ y.2.1.getD 0 0) then some (x.1.1,n,y.1.1) else none
def pairs := data.flatMap fun x => data.map fun y => (x,y)
def tested := (pairs.filter fun p => decide (p.1.2.1.getD 0 0 < p.2.1) && decide (p.2.1 < p.1.1)).length
#eval (pool.length,lims.length,data.all fun d => d.2.2)
#eval data.map fun d => (d.1.1,d.2.1.map fun x => x.1)
#eval (tested,bachBad.length)
