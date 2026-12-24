import RoadMixedFastTape
/-! Times of the library's functions and of the fast ones on growing families. Both run in the interpreter of Lean, on the same tapes. -/
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.RoadMixedFast LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
abbrev P := LogicUnity.TrackA.Raw.Pat
/-- The tape of `realize 0 e`, by the fast printer (`printF_eq`). -/
def tp (e : Expr) : P := stem ++ (printF 0 (epsStep 5) e).1
def lft : ℕ → Expr | 0 => .seed | n+1 => .move 0 (lft n) .seed []
def rgt : ℕ → Expr | 0 => .seed | n+1 => .move 0 .seed (rgt n) []
def kid : ℕ → Expr | 0 => .seed | n+1 => .move 0 .seed .seed [(some (kid n), 0)]
def rai (n : ℕ) : Expr := .move n .seed .seed []
def kids (n : ℕ) : Expr := .move 0 .seed .seed (List.replicate n (some (rai 0), 0))
def mixd : ℕ → Expr | 0 => .seed | n+1 => .move n (rai n) (mixd n) [(some (mixd n), 0)]
/-- the word 0, 1, …, m+1, m+1, …, 2 of `script_size` -/
def expo (m : ℕ) : Mixed := .move .seed .seed 1 (fun _ => .seed) (List.range (m+2) ++ (List.range m).reverse.map (· + 2))
def ms {α : Type} (size : α → ℕ) (x : Unit → α) : IO (α × ℕ) := do
  let a ← IO.monoMsNow
  let r := x ()
  if size r == 987654321 then IO.println "?"
  let b ← IO.monoMsNow
  return (r, b - a)
def E := epsStep 5
def cs : Option Ordering → ℕ | some .lt => 1 | some .eq => 2 | some .gt => 3 | none => 4
def row (nm : String) (U : P) (old : Bool) : IO Unit := do
  let len := fun o : Option P => (o.getD []).foldl (fun n r => n + r.1.length) 0
  let ((r, n), t) ← ms (fun x => len x.1 + x.2) fun _ => rewriteFast E E U
  let V := r.getD []
  let ((c, k), t') ← ms (fun x => cs x.1 + x.2) fun _ => compareFast E E U V
  let s := s!"{nm} | {U.length - 3} | {V.length - 3} | {n} | {t} | {if c == some .eq then "equal" else "WRONG"} | {k} | {t'}"
  if old then
    let (o, a) ← ms len fun _ => rewriteTape E E U
    let (q, b) ← ms cs fun _ => compareQi U V
    IO.println s!"{s} | {a} {if o == r then "same" else "DIFFERENT"} | {b} {if q == c then "same" else "DIFFERENT"}"
  else IO.println s!"{s} | - | -"
