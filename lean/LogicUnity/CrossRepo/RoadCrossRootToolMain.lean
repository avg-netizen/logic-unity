import LogicUnity.CrossRepo.RoadCrossRootTool

/-!
# The command-line front end of `RoadCrossRootTool`

Reading of the input, printing, and the clock are here, with no theorems; every answer comes from `Tool.answer`
(`answer_means`). Started by `lanes/main/agents-2026-12-23/tape-tool/tape.sh`; usage in the `README.md` there. It is a module of the
library only because a compiled module loads faster than a script.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack

/-! ## Reading and writing tapes -/

/-- The step of a row, where the length of the row fixes it; `patternSyntax` allows no other value there. -/
def forced (r : List Nat) : Option Nat :=
  if r.length % 2 = 1 then some ((r.length-1)/2) else if r.length = 4 then some 1 else none

def readNat (cs : List Char) : Option (Nat × List Char) :=
  let d := cs.takeWhile Char.isDigit
  if d.isEmpty then none else some ((String.ofList d).toNat!,cs.drop d.length)

partial def readRow (cs : List Char) (acc : List Nat) : Except String (List Nat × List Char) :=
  match readNat cs with
  | some (n,',' :: r) => readRow r (n::acc)
  | some (n,')' :: r) => .ok ((n::acc).reverse,r)
  | _ => .error s!"expected a number followed by a comma or a closing bracket at '{String.ofList (cs.take 12)}'"

partial def readTape (cs : List Char) (acc : Pat) : Except String Pat := do
  match cs with
  | [] => return acc.reverse
  | '(' :: r =>
    let (row,r) ← readRow r []
    match r with
    | '/' :: r =>
      match readNat r with
      | some (k,r) => readTape r ((row,k)::acc)
      | none => throw s!"row {acc.length+1}: a number must follow the slash"
    | _ => match forced row with
      | some k => readTape r ((row,k)::acc)
      | none => throw s!"row {acc.length+1} has {row.length} entries, so its step is not fixed by its length; write /{row.length/2} or /{row.length/2-1} after it"
  | _ => throw s!"expected an opening bracket at '{String.ofList (cs.take 12)}'"

def parse (s : String) : Except String Pat := do
  let P ← readTape (s.toList.filter fun c => !c.isWhitespace) []
  if P.isEmpty then throw "no rows" else return P

def showTape (P : Pat) : String := String.join (P.map fun r =>
  "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++ if forced r.1 = some r.2 then "" else s!"/{r.2}")

/-! ## Writing ordinals. `w` is omega, `e_x` the epsilon number with index `x`, `C` the constant `coreBound`. -/

/-- A sum; equal neighbours are written once with their number. -/
def sumS (l : List String) : String :=
  let g := l.foldl (fun (a : List (String × Nat)) s => match a with
    | (t,n)::r => if s = t then (t,n+1)::r else (s,1)::a
    | [] => [(s,1)]) []
  if g.isEmpty then "0" else
    " + ".intercalate (g.reverse.map fun (s,n) => if n = 1 then s else if s = "1" then toString n else s!"{s}*{n}")

def par (s : String) : String := if s.any (fun c => c = ' ' || c = '*' || c = '^') then s!"({s})" else s

def powS (e : String) : String := if e = "0" then "1" else if e = "1" then "w" else s!"w^{par e}"

def noteS : ONote → String
  | .zero => "0"
  | .oadd e n a =>
    let p := powS (noteS e)
    let h := if n.1 = 1 then p else if p = "1" then toString n.1 else s!"{p}*{n.1}"
    match a with
    | .zero => h
    | _ => s!"{h} + {noteS a}"

/-- `S_n(p, q, c)` is the value of `.move n p q c`: `sectionAfter (stage F n) p q c`. -/
partial def exprS : Expr → String
  | .seed => "C"
  | .move n p q c =>
    let digit := fun (d : Option Expr × NONote) => match d with
      | (none,e) => powS (noteS e.1)
      | (some u,e) => if e.1 = 0 then exprS u else powS s!"{exprS u} + {noteS e.1}"
    s!"S_{n}({exprS p}, {exprS q}, {sumS (c.map digit)})"

def cnfS (c : Cnf) : String := sumS (c.map fun
  | (none,e) => powS (noteS e.1)
  | (some u,e) => if e.1 = 0 then exprS u else powS s!"{exprS u} + {noteS e.1}")

/-- The rank of a description; a single expression is its own epsilon number (`pureD_rank`). -/
def descS (D : Desc) : String := match asExpr D with
  | some w => exprS w
  | none => match D with
    | .low f => s!"e_{par (noteS f.1)}"
    | .idx c => s!"e_({cnfS c})"

/-- A name: the number of the chain, and the way from its root. -/
def nameS (i : Walk.CutAddr) : String :=
  s!"chain {i.1}" ++ String.join (i.2.map fun
    | .call n => s!", call {n}"
    | .cut n => s!", cut {n}")

partial def termS (t : Ot) : String :=
  let rec go : Ot → List String
    | .z => []
    | .ep D r => descS D :: go r
    | .pw e r => powS (termS e) :: go r
  sumS (go t)

/-! ## The clock -/

/-- Runs one question with a limit in ms. `none`: no answer within the limit. The run is not stopped, it ends with
the program. -/
def ask (q : Request) (limit : Nat) : IO (Option Reply × Nat) := do
  let start ← IO.monoMsNow
  let t := Task.spawn (prio := .dedicated) fun _ => answer q
  let mut wait : UInt32 := 1
  while !(← IO.hasFinished t) && (← IO.monoMsNow) - start < limit do
    IO.sleep wait
    wait := min 50 (wait*2)
  let ms := (← IO.monoMsNow) - start
  if ← IO.hasFinished t then return (some t.get,ms) else return (none,ms)

structure Opts where
  limit : Nat := 60000
  times : Bool := false
  cover : Bool := false
  both : Bool := false

def say (o : Opts) (label text : String) (ms : Option Nat := none) : IO Unit := do
  let t := match ms with | some m => if o.times then s!"   [{m} ms]" else "" | none => ""
  IO.println s!"{label}: {text}{t}"
  (← IO.getStdout).flush

/-- What is known of a tape after its questions. -/
inductive Known
  | bad                 -- not valid
  | term (t : Ot)       -- the rank, as a term: in `OrdZ`
  | desc (D : Desc)     -- the rank, by a description: in the recursive class
  | inK                 -- in `OrdK`; the rank has a name only
  | no                  -- outside all classes
  | late                -- not all questions answered, and no rank

def Known.term? : Known → Option Ot
  | .term t => some t
  | .desc D => some (.ep D .z)
  | _ => none

/-- The same question at the depths or budgets `k`, `step*k`, … until an answer or the end of the time (`wide_halts`, `inK_halts`).
A finished answer of the two searches stays the same at every larger depth (`askF_mono`, `askB_mono`). Each run starts again, so the
first depth is not small. -/
partial def deepen (q : Nat → Request) (step k : Nat) (o : Opts) (spent : Nat := 0) : IO (Option Reply × Nat) := do
  let (r,ms) ← ask (q k) (o.limit - spent)
  match r with
  | none => return (none,spent+ms)
  | some .more => if spent+ms ≥ o.limit then return (none,spent+ms) else deepen q step (step*k) o (spent+ms)
  | some r => return (some r,spent+ms)

def late (o : Opts) : String := s!"not decided within the limit of {o.limit/1000} s"

/-- The larger classes, for a valid tape that was not found in the recursive class. -/
def larger (P : Pat) (o : Opts) : IO Known := do
  let (r,ms) ← deepen (.wide · P) 8 64 o
  match r with
  | some (.wide t) =>
    say o "class OrdZ" "yes" ms
    say o "rank" (termS t)
    return .term t
  | some .no => say o "class OrdZ" "no" ms
  | _ => say o "class OrdZ" (late o) ms
  let (r',ms) ← deepen (.inK · P) 8 64 o
  match r' with
  | some .inK => say o "class OrdK" "yes" ms; return .inK
  | some .no => say o "class OrdK" "no" ms; return .no
  | _ => say o "class OrdK" (late o) ms; return .late

def one (P : Pat) (o : Opts) : IO Known := do
  say o "tape" s!"{showTape P}   ({P.length} rows)"
  let (r,ms) ← ask (.valid P) o.limit
  match r with
  | some (.valid true) => say o "valid" "yes"
  | some (.valid false) => say o "valid" "no"; return .bad
  | _ => say o "valid" (late o) ms; return .late
  let (r,ms) ← ask (.look P) o.limit
  match r with
  | some (.look .invalid) => say o "valid" "no" ms; return .bad
  | some (.look (.small n)) =>
    say o "recursive class" "no" ms
    say o "rank" s!"{noteS n.1}   (below e_0)"
    return .term (.ofTm (LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.ofNote n.1))
  | some (.look (.base D S Q)) =>
    say o "recursive class" "yes" ms
    say o "rank" (descS D)
    if S = P then say o "shortest tape" "the tape itself"
    else say o "shortest tape" s!"{showTape S}   ({S.length} rows)"
    if o.both then say o "tape of canonF" s!"{showTape Q}   ({Q.length} rows)"
    return .desc D
  | some (.look .outside) => say o "recursive class" "no" ms; larger P o
  | _ => say o "recursive class" (late o) ms; larger P o

/-- Asked only for tapes with a term or in `OrdK`. -/
def theName (label : String) (P : Pat) (o : Opts) : IO (Option Walk.CutAddr) := do
  let (r,ms) ← deepen (.name · P) 2 24 o
  match r with
  | some (.name i) => say o label (nameS i) ms; return some i
  | _ => say o label (late o) ms; return none

def order (r : Option Reply) (ms : Nat) (o : Opts) : IO UInt32 := do
  match r with
  | some (.order .lt) => say o "comparison" "less: the rank of the first is smaller" ms; return 0
  | some (.order .eq) => say o "comparison" "equal: the two tapes have the same rank" ms; return 0
  | some (.order .gt) => say o "comparison" "greater: the rank of the first is larger" ms; return 0
  | _ => say o "comparison" (late o) ms; return 3

def covering (a b : Known) (o : Opts) : IO UInt32 := do
  match a,b with
  | .desc D,.desc E =>
    let mut c : UInt32 := 0
    for (l,q) in [("first covered by second",Request.cover D E),("second covered by first",Request.cover E D)] do
      let (r,ms) ← ask q o.limit
      match r with
      | some (.cover b) => say o l (if b then "yes" else "no") ms
      | _ => say o l (late o) ms; c := 3
    return c
  | _,_ => say o "covering" "answered for two tapes of the recursive class only (outside it `cov` is false)"; return 0

def two (P Q : Pat) (o : Opts) : IO UInt32 := do
  IO.println "first"
  let a ← one P o
  IO.println "second"
  let b ← one Q o
  let fits := fun (k : Known) => k.term?.isSome || k matches .inK
  match a.term?,b.term? with
  | some s,some t =>
    let (r,ms) ← ask (.order s t) o.limit
    let c ← order r ms o
    let d ← if o.cover then covering a b o else pure 0
    return max c d
  | _,_ =>
    if fits a && fits b then
      let i ← theName "name of the first rank" P o
      let j ← theName "name of the second rank" Q o
      match i,j with
      | some i,some j =>
        let (r,ms) ← ask (.names i j) o.limit
        return ← order r ms o
      | _,_ => say o "comparison" "not decided: a name is missing"; return 3
    say o "comparison" "not decided: at least one of the two ranks was not read"
    return match a,b with
      | .bad,_ => 1
      | _,.bad => 1
      | .no,_ => 2
      | _,.no => 2
      | _,_ => 3

def usage : String := "usage: tape.sh [--limit SECONDS] [--times] [--cover] [--both] TAPE [TAPE]
       tape.sh --batch FILE      one question in each line, with its options
A tape: (0,1,2)(0,1,2,3)(0,1,2,3,4,5)/3 ... The step after the slash is needed for rows with 6, 8, ... entries only.
A tape can also be @FILE. Exit codes: 0 all questions asked were answered, with a rank, a name or a comparison; 1 a tape is not valid
or not readable; 2 a tape is outside all classes (the other one may be undecided); 3 something was not decided within the limit."

partial def opts : List String → Opts → Except String (Opts × List String)
  | "--limit" :: n :: r, o => match n.toNat? with
    | some n => if n = 0 then throw "the limit must be at least 1 second" else opts r {o with limit := n*1000}
    | none => throw "the limit is a whole number of seconds"
  | "--times" :: r, o => opts r {o with times := true}
  | "--both" :: r, o => opts r {o with both := true}
  | "--cover" :: r, o => opts r {o with cover := true}
  | a :: r, o => if a.startsWith "--" then throw s!"unknown option {a}" else do
      let (o,l) ← opts r o
      return (o,a::l)
  | [], o => return (o,[])

def load (s : String) : IO (Except String Pat) := do
  let s ← if s.startsWith "@" then IO.FS.readFile ⟨(s.drop 1).toString⟩ else pure s
  return parse s

def run (args : List String) : IO UInt32 := do
  match opts args {} with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 1
  | .ok (o,l) =>
    let mut ps : List Pat := []
    for s in l do
      match ← load s with
      | .ok P => ps := ps ++ [P]
      | .error e => IO.eprintln s!"cannot read the tape: {e}"; return 1
    match ps with
    | [P] => match ← one P o with
      | .bad => return 1
      | .no => return 2
      | .late => return 3
      | .inK => return if (← theName "name of the rank" P o).isSome then 0 else 3
      | _ => return 0
    | [P,Q] => two P Q o
    | _ => IO.eprintln usage; return 1

/-- One question in each line; empty lines and lines that begin with `#` are left out. The program is loaded once. Returns the
largest exit code. -/
def batch (file : String) : IO UInt32 := do
  let mut worst : UInt32 := 0
  for l in (← IO.FS.readFile ⟨file⟩).splitOn "\n" do
    let ws := (l.splitOn " ").filter (· ≠ "")
    if ws.isEmpty || l.startsWith "#" then continue
    IO.println s!"== {l}"
    worst := max worst (← run ws)
  return worst

/-- `IO.Process.exit` also ends a question that is still running. -/
def main (args : List String) : IO Unit := do
  let c ← match args with
    | ["--batch",f] => batch f
    | _ => run args
  (← IO.getStdout).flush
  IO.Process.exit c.toUInt8

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli
