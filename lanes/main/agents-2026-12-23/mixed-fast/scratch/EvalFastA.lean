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
#eval row "right 2" (tp (rgt 2)) true
#eval row "right 3" (tp (rgt 3)) true
#eval row "right 4" (tp (rgt 4)) true
#eval row "right 8" (tp (rgt 8)) false
#eval row "right 16" (tp (rgt 16)) false
#eval row "right 32" (tp (rgt 32)) false
#eval row "kid 1" (tp (kid 1)) true
#eval row "kid 2" (tp (kid 2)) true
#eval row "kid 3" (tp (kid 3)) true
#eval row "kid 6" (tp (kid 6)) false
#eval row "kid 12" (tp (kid 12)) false
#eval row "left 2" (tp (lft 2)) true
#eval row "left 4" (tp (lft 4)) true
#eval row "left 6" (tp (lft 6)) false
#eval row "raise 2" (tp (rai 2)) true
#eval row "raise 4" (tp (rai 4)) true
#eval row "raise 20" (tp (rai 20)) false
#eval row "mix 1" (tp (mixd 1)) true
#eval row "mix 2" (tp (mixd 2)) false
#eval row "mix 3" (tp (mixd 3)) false
#eval row "word 4" (expo 4 |>.tape epsStep) true
#eval row "word 8" (expo 8 |>.tape epsStep) true
#eval row "word 12" (expo 12 |>.tape epsStep) true
#eval row "word 24" (expo 24 |>.tape epsStep) false
#eval row "word 48" (expo 48 |>.tape epsStep) false
#eval row "kids 2" (tp (kids 2)) true
#eval row "kids 10" (tp (kids 10)) false
