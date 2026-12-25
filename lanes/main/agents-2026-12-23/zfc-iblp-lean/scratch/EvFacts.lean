import RoadIblpFacts
import Mathlib.Data.Finset.Sort
open LogicUnity.CrossRepo RoadIblpRows RoadIblpDiagram RoadIblpScan RoadIblpFacts
def r (l : ℕ) (p : List ℕ) : DRow := ⟨p.toFinset, l, ∅⟩
def D : Diagram := [r 1 [0,1], r 1 [0,1,2], r 2 [0,1,2,3], r 1 [2,3,4], r 2 [2,3,4,5], r 1 [4,5,6]]
def shapeB (r : DRow) (N : ℕ) : Bool := decide (N ∈ r.pts ∧ (∀ x ∈ r.pts, x ≤ N) ∧ 0 < r.step ∧ r.step < r.pts.card ∧
  (r.step = 1 ∨ r.pts.card = 2 * r.step ∨ r.pts.card + 1 = 2 * r.step))
def mf (X : Diagram) (book : List (Finset ℕ)) (r : DRow) : Bool :=
  shapeB r (X.length + 1) &&
  decide (∀ b ∈ r.marks, b ∈ r.pts ∧ 0 < cnt r.pts b ∧ cnt r.pts b + r.step < r.pts.card) &&
  decide (r.marks = ∅ ∨ r.pts.card ≤ 2 * r.step) &&
  decide (∀ b ∈ r.marks, ∀ s ∈ recordOf X book r b, Row.source r b < s ∧ s < Row.after r b) &&
  decide ((markC r (recordOf X book r)).pts.card = r.pts.card + 2 * ∑ b ∈ r.marks, (recordOf X book r b).card)
/-- number of good and bad stages, and of stages with a nonempty record at a mark -/
def st : ℕ → Diagram → List (Finset ℕ) → List DRow → ℕ × ℕ × ℕ
  | 0, _, _, _ => (0,0,0)
  | _ + 1, _, _, [] => (0,0,0)
  | f + 1, X, book, r :: rest =>
    let s := markC r (recordOf X book r)
    let N := X.length + 1
    let T := native X s
    let (a,b,c) := st f (X ++ family N s T) (book ++ (T :: List.replicate T.card ∅)) (rest.map (raise N T.card))
    (a + (if mf X book r then 1 else 0), b + (if mf X book r then 0 else 1), c + (if s.pts.card ≠ r.pts.card then 1 else 0))
def readyB (X : Diagram) : Bool :=
  let C := last X; let p := Row.pivot C
  decide (0 < p) && decide (p < X.length) && (List.range (X.length + 1)).all fun v => v < p ||
    decide (∀ x ∈ (row X v).pts, Row.low C ≤ x → x < p → x ∈ C.pts ∧ C.step ≤ cnt C.pts x)
def onWay (X : Diagram) : ℕ → ℕ → Finset ℕ
  | 0, v => {v}
  | f + 1, v => if v = 0 then {0} else insert v (onWay X f (Row.father (row X v)))
def waysB (X : Diagram) : Bool := (List.range X.length).all fun i => decide ((row X (i+1)).pts ⊆ onWay X (i+2) (i+1))
def test (is : List ℕ) : String := Id.run do
  let mut X := D
  let mut t := (0,0,0)
  let mut bad := 0
  for i in is do
    if 0 < Row.pivot (last X) then
      for k in [1,2] do
        let (a,b,c) := st (fresh X k).length X.dropLast (List.replicate (X.length - 1) ∅) (fresh X k)
        t := (t.1 + a, t.2.1 + b, t.2.2 + c)
      for m in [0,1,2] do
        if !readyB (copies X m) then bad := bad + 1
    if !waysB X then bad := bad + 1
    if !((List.range X.length).all fun i => shapeB (row X (i+1)) (i+1)) then bad := bad + 1
    X := op X i
  return s!"{t.1} {t.2.1} {t.2.2} {bad}"
#eval IO.println ("\n".intercalate ([[1, 3, 1, 0],[4, 1, 3, 0, 1, 0, 1],[2, 2, 0, 2, 1],[3, 1],[1, 1, 4, 2, 1],[1, 2, 2],[1, 1, 0, 4, 0, 1, 1, 1],[1, 1, 1, 1, 2, 3, 1, 1, 1, 1, 0, 1],[1, 1, 1, 0, 1, 1, 4, 2],[0, 2, 3, 1, 0, 1, 1, 1, 2],[1, 1, 2, 2, 3, 1, 0, 1, 0, 1, 4],[2, 4],[1, 2, 2, 0, 0],[2, 1, 0],[4, 2, 1, 1],[1, 2, 0, 2, 1, 4],[0, 2, 0, 1, 1, 2],[1, 1, 1, 1, 3, 2, 0, 1, 1, 1],[4, 0, 1],[3, 1, 2, 1, 3, 0, 0, 2, 0, 1],[1, 1, 2, 3, 2, 1, 0, 0],[1, 1, 1, 3, 2, 1],[0, 1, 2, 1, 1, 0, 4, 2],[1, 2, 2, 1],[2, 3, 3, 1, 1, 1],[0, 2, 4],[3, 2, 1],[0, 2, 1, 2],[2, 4, 2, 1, 0, 4, 1, 0],[1, 2, 1],[1, 3, 1, 1, 3, 1],[0, 2, 2, 1, 1, 1, 2, 1, 4],[1, 1, 3, 1, 3, 2],[4, 1, 4, 1],[2, 1, 2, 1, 1, 4, 1],[2, 1, 3, 0, 2, 1],[2, 2, 4, 4, 3, 1],[0, 1, 1, 2, 2, 2, 3, 1, 1, 1, 3],[0, 2, 1, 1, 0, 1, 0, 1, 1, 2, 1, 2, 0],[2, 1, 2, 2, 0, 2, 1],[3, 1, 0, 1, 2],[4, 2, 0],[1, 0, 2, 2, 1, 0, 1, 2, 2, 1],[1, 1, 4, 1, 2, 2, 1],[1, 1, 2, 2, 2, 2, 1, 1, 2],[1, 3],[2, 0],[2, 2, 2, 1, 1, 2],[2, 2, 1, 2, 1],[4, 1, 2, 1, 3, 1, 2],[2, 0, 1, 1, 2, 1],[2, 0, 0, 3],[2, 1, 1, 0, 1, 4, 2, 0],[1, 1, 2, 0, 1, 2, 1, 4, 1],[1, 1, 2, 2, 2, 2, 0, 0],[1, 1, 2, 3],[2, 1, 3, 2, 0, 1],[3, 3, 2, 1, 0, 0],[2, 2, 3, 0, 3],[0, 2, 4]].map test))
