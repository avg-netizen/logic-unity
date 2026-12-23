import LogicUnity.CrossRepo.RoadCrossRootToolMore

/-!
# The command-line front end of `RoadCrossRootTool` and `RoadCrossRootToolMore`

Reading of the input and printing are here, with no theorems; every answer comes from `Tool.More.answer` (`Tool.More.answer_means`; for the first
questions this is `Tool.answer`, `Tool.answer_means`).
Started by `lanes/main/agents-2026-12-23/tape-tool/tape.sh`, which also has the clock; usage in the `README.md` there. It is a module of the
library only because a compiled module loads faster than a script.

This program is the worker of `tape.sh`. It marks each question with a line that begins with the character 1. If a question takes longer than `--limit` or too much memory, `tape.sh` starts it again with the number of that question; such a question is not asked, and counts as not decided.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.Ask (WT Ty)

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

/-- White space between two digits: `1 2` is not read as `12`. -/
def glued (cs : List Char) : Bool := go false false cs
where go (digit gap : Bool) : List Char → Bool
  | [] => false
  | c :: r => if c.isWhitespace then go digit true r else (digit && gap && c.isDigit) || go c.isDigit false r

def parse (s : String) : Except String Pat := do
  if glued s.toList then throw "white space between two digits"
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

/-- A normal term. -/
partial def teS (t : LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te Ix) : String :=
  let rec go : LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te Ix → List String
    | .z => []
    | .ep D r => descS D.d :: go r
    | .pw e r => powS (teS e) :: go r
  sumS (go t)

mutual
/-- An epsilon number of a term of `OrdW`, in the notation of `descS`: `S_i(p, q, c)` is the value of `.mv i p q c`. -/
partial def atS : Wide.At → String
  | .sd => "C"
  | .ix c => s!"e_{par (tmS c)}"
  | .mv i p q c => s!"S_{i}({atS p}, {atS q}, {tmS c})"
partial def tmS (t : Wide.Tm) : String :=
  let rec go : Wide.Tm → List String
    | .z => []
    | .pw e r => powS (tmS e) :: go r
    | .at a r => atS a :: go r
  sumS (go t)
end

/-- A term of `OrdW`. -/
def wtS (s : WT) : String := tmS s.tm

/-! ## Reading and writing typed terms -/

/-- With the strength of the outer sign: 0 sum, 1 product, 2 power, 3 none. -/
def txS : Nat → Tx → String
  | _, .num n => toString n
  | _, .om => "w"
  | _, .eps D => descS D.d
  | k, .add a b => br (k > 0) s!"{txS 0 a} + {txS 1 b}"
  | k, .mul a b => br (k > 1) s!"{txS 1 a}*{txS 2 b}"
  | k, .pow a b => br (k > 2) s!"{txS 3 a}^{txS 2 b}"
where br (b : Bool) (s : String) : String := if b then s!"({s})" else s

/-- The same for a term as it was typed. -/
def tyS : Nat → Ty → String
  | _, .num n => toString n
  | _, .om => "w"
  | _, .sd => "C"
  | _, .eps a => s!"e_{tyS 3 a}"
  | _, .pt i p q c => s!"S_{i}({tyS 0 p}, {tyS 0 q}, {tyS 0 c})"
  | k, .add a b => txS.br (k > 0) s!"{tyS 0 a} + {tyS 1 b}"
  | k, .mul a b => txS.br (k > 1) s!"{tyS 1 a}*{tyS 2 b}"
  | k, .pow a b => txS.br (k > 2) s!"{tyS 3 a}^{tyS 2 b}"

mutual
partial def readSum (cs : List Char) : Except String (Ty × List Char) := do
  let (a,r) ← readMul cs
  moreSum a r
partial def moreSum (a : Ty) : List Char → Except String (Ty × List Char)
  | '+' :: r => do let (b,r) ← readMul r; moreSum (.add a b) r
  | r => return (a,r)
partial def readMul (cs : List Char) : Except String (Ty × List Char) := do
  let (a,r) ← readPow cs
  moreMul a r
partial def moreMul (a : Ty) : List Char → Except String (Ty × List Char)
  | '*' :: r => do let (b,r) ← readPow r; moreMul (.mul a b) r
  | r => return (a,r)
partial def readPow (cs : List Char) : Except String (Ty × List Char) := do
  let (a,r) ← readAtom cs
  match r with
  | '^' :: r => do let (b,r) ← readPow r; return (.pow a b,r)
  | r => return (a,r)
partial def readAtom : List Char → Except String (Ty × List Char)
  | '(' :: r => do
    let (a,r) ← readSum r
    return (a,← close r)
  | 'w' :: r => return (.om,r)
  | 'C' :: r => return (.sd,r)
  | 'e' :: '_' :: r => do
    let (a,s) ← readAtom r
    return (.eps a,s)
  | 'S' :: '_' :: r => do
    match readNat r with
    | some (n,'(' :: r) =>
      let (p,r) ← readSum r
      let (q,r) ← readSum (← comma r)
      let (c,r) ← readSum (← comma r)
      return (.pt n p q c,← close r)
    | _ => throw "S_ must be followed by a number and three arguments in brackets"
  | cs => match readNat cs with
    | some (n,r) => if n > 5000 then throw s!"the number {n} is too large; the limit is 5000" else return (.num n,r)
    | none => throw s!"expected a number, w, C, e_, S_ or a bracket at '{String.ofList (cs.take 12)}'"
partial def close : List Char → Except String (List Char)
  | ')' :: r => return r
  | cs => throw s!"expected a closing bracket at '{String.ofList (cs.take 12)}'"
partial def comma : List Char → Except String (List Char)
  | ',' :: r => return r
  | cs => throw s!"expected a comma at '{String.ofList (cs.take 12)}'"
end

/-- The text as it is, for `--write-wide`. -/
def readText (s : String) : Except String Ty := do
  if glued s.toList then throw "white space between two digits"
  let (a,r) ← readSum (s.toList.filter fun c => !c.isWhitespace)
  if r.isEmpty then return a else throw s!"cannot read on at '{String.ofList (r.take 12)}'"

/-- As a term over the descriptions, for `--write`. -/
def toTx : Ty → Except String Tx
  | .num n => return .num n
  | .om => return .om
  | .sd => match mkIx (pureD .seed) with
    | some D => return .eps D
    | none => throw "C"
  | .eps a => do
    let a ← toTx a
    match epsIx a.nt.t with
    | some D => return .eps D
    | none => throw s!"e_({txS 0 a}): the index must be below e_0, or a sum in the form that the tool prints (its first summand at least C, no finite summand); --write-wide reads more terms"
  | .pt n p q c => do
    let p ← toTx p
    let q ← toTx q
    let c ← toTx c
    match moveIx n p.nt.t q.nt.t c.nt.t with
    | some D => return .eps D
    | none => throw s!"S_{n}({txS 0 p}, {txS 0 q}, {txS 0 c}): only the normal forms that the tool prints are read; --write-wide reads more terms"
  | .add a b => return .add (← toTx a) (← toTx b)
  | .mul a b => return .mul (← toTx a) (← toTx b)
  | .pow a b => return .pow (← toTx a) (← toTx b)

def readTerm (s : String) : Except String Tx := do toTx (← readText s)

/-! ## Questions -/

structure Opts where
  /-- In ms; 0: no limit. -/
  limit : Nat := 0
  /-- Only for the texts: the memory for a question in GB, set by `tape.sh`. -/
  mem : String := "6"
  times : Bool := false
  cover : Bool := false
  op : Option Op := none
  write : Option String := none
  /-- A term for `OrdW`. -/
  writeW : Option String := none
  /-- Go on with searches that may not end. -/
  further : Bool := false
  calls : Option Nat := none
  sequence : Option Nat := none
  /-- The counter at the start of a run. -/
  runFrom : Option Nat := none
  steps : Nat := 10000
  /-- Ask without printing. -/
  quiet : Bool := false
  /-- The numbers of the questions that took too long before. -/
  dead : List Nat := []

/-- The number of the next question. -/
abbrev Cnt := IO.Ref Nat

/-- A line for `tape.sh`, not for the reader. -/
def mark (s : String) : IO Unit := do
  IO.println ("\x01" ++ s)
  (← IO.getStdout).flush

/-- Asks `q k`, `q (step*k)`, … until there is an answer. One question for the clock. `none`: it took too long.
A finished answer of the searches for the classes stays the same at every larger depth (`askF_mono`, `askB_mono`), and on valid tapes with a rank
there is one (`wide_halts`, `inK_halts`, `inP_halts`, `inW_halts`, `inA_halts`). The search for a name ends on every tape of `OrdK` (`name_halts` in `RoadCrossRootOpsFacts`).
Each run starts again, so the first depth is not small. -/
def deepenM (n : Cnt) (o : Opts) (q : Nat → More.Request) (step k : Nat) : IO (Option More.Reply × Nat) := do
  let i ← n.modifyGet fun i => (i,i+1)
  if o.dead.contains i then return (none,o.limit)
  mark s!"ask {i} {o.limit}"
  let start ← IO.monoMsNow
  let mut k := k
  let mut r := More.Reply.more
  repeat
    let j := k
    r ← IO.wait (Task.spawn (prio := .dedicated) fun _ => More.answer (q j))
    if r matches .more | .old .more then k := step*k else break
  let ms := (← IO.monoMsNow) - start
  mark "ok"
  return (some r,ms)

/-- A question of `Tool.answer`. -/
def deepen (n : Cnt) (o : Opts) (q : Nat → Request) (step k : Nat) : IO (Option Reply × Nat) := do
  let (r,ms) ← deepenM n o (fun k => .old (q k)) step k
  return (match r with | some (.old r) => some r | _ => none,ms)

def ask (n : Cnt) (o : Opts) (q : Request) : IO (Option Reply × Nat) := deepen n o (fun _ => q) 2 1
def askM (n : Cnt) (o : Opts) (q : More.Request) : IO (Option More.Reply × Nat) := deepenM n o (fun _ => q) 2 1

def say (o : Opts) (label text : String) (ms : Option Nat := none) : IO Unit := do
  if o.quiet then return
  let t := match ms with | some m => if o.times && !text.startsWith "not decided" then s!"   [{m} ms]" else "" | none => ""
  IO.println s!"{label}: {text}{t}"
  (← IO.getStdout).flush

/-- What is known of a tape after its questions. For a sum, product or power `no` means: no term. -/
inductive Known
  | bad                 -- not valid
  | term (s : NT)       -- the rank, as a term: in `OrdZ`
  | prod (s : NT)       -- the rank, as a term: in `OrdP`, by the last search only
  | desc (D : Desc) (s : NT)     -- the rank, by a description: in the recursive class
  | wide (s : WT)       -- the rank, as a term of `OrdW`
  | inK                 -- in `OrdK`; the rank has a name only
  | inA                 -- in `OrdA` only
  | no                  -- outside all classes
  | late                -- not all questions answered, and no rank

def Known.term? : Known → Option NT
  | .term s => some s
  | .prod s => some s
  | .desc _ s => some s
  | _ => none

/-- Has it a term? -/
def Known.hasTerm (k : Known) : Bool := k.term?.isSome || k matches .wide _

/-- `ntOf` answers on every term that was read (`Found.nt`), so `late` does not occur here. -/
def known (t : Ot) (f : NT → Known := .term) : Known := match ntOf t with
  | some s => f s
  | none => .late

def late (o : Opts) : String :=
  if o.limit = 0 then s!"not decided within {o.mem} GB of memory" else s!"not decided within the limits ({o.limit/1000} s, {o.mem} GB of memory)"

def rowsS (P : Pat) (more : String := "") : String := s!"{showTape P}   ({P.length} rows{more})"

/-- The canonical tape, for a tape with a term. -/
def canon (n : Cnt) (P : Pat) (k : Known) (o : Opts) : IO Unit := do
  if o.quiet then return
  let some s := k.term? | return
  let (r,ms) ← ask n o (.canon s)
  match r with
  | some (.made _ C _ _) => say o "canonical tape" (if C = P then "the tape itself" else rowsS C "; not always the shortest") ms
  | _ => say o "canonical tape" (late o) ms

/-- The same for a tape with a term of `OrdW`. -/
def canonW (n : Cnt) (P : Pat) (s : WT) (o : Opts) : IO Unit := do
  if o.quiet then return
  let (r,ms) ← askM n o (.canonW s)
  match r with
  | some (.madeW _ (some C)) => say o "canonical tape" (if C = P then "the tape itself" else rowsS C "; not always the shortest") ms
  | _ => say o "canonical tape" (late o) ms

/-- The larger classes, for a valid tape that was not found in the recursive class. `OrdP` is asked last, since its search can take long, and only if
the tape is not found in `OrdK`, or if a term is needed for a sum, a product or a power. Then `OrdW`, and `OrdA` if no term is needed; these contain `OrdP` and `OrdK`. -/
def larger (n : Cnt) (P : Pat) (o : Opts) : IO Known := do
  let (r,ms) ← deepen n o (.wide · P) 8 64
  match r with
  | some (.wide t) =>
    say o "class OrdZ" "yes" ms
    say o "rank" (termS t)
    canon n P (known t) o
    return known t
  | some .no => say o "class OrdZ" "no" ms
  | _ => say o "class OrdZ" (late o) ms
  let (r',ms) ← deepen n o (.inK · P) 8 64
  match r' with
  | some .inK => say o "class OrdK" "yes" ms; if o.op.isNone then return .inK
  | some .no => say o "class OrdK" "no" ms
  | _ => say o "class OrdK" (late o) ms
  let (r'',ms) ← if o.quiet then pure (none,0) else deepen n o (.inP · P) 8 64   -- `OrdW` contains `OrdP`
  match r'' with
  | some (.inP s) =>
    say o "class OrdP" "yes" ms
    say o "rank" (teS s.t)
    canon n P (.prod s) o
    return .prod s
  | some .no => say o "class OrdP" "no" ms
  | _ => say o "class OrdP" (late o) ms
  let (w,ms) ← deepenM n o (.inW · P) 8 64
  match w with
  | some (.inW s) =>
    say o "class OrdW" "yes" ms
    say o "rank" (wtS s)
    canonW n P s o
    return .wide s
  | some .no => say o "class OrdW" "no" ms
  | _ => say o "class OrdW" (late o) ms
  if o.op.isSome then return if w matches some .no then .no else .late
  let (a,ms) ← deepenM n o (.inA · P) 8 64
  match a with
  | some .inA => say o "class OrdA" "yes" ms; return .inA
  | some .no => say o "class OrdA" "no" ms; return .no
  | _ => say o "class OrdA" (late o) ms; return .late

def one (n : Cnt) (P : Pat) (o : Opts) : IO Known := do
  say o "tape" (rowsS P)
  let (r,ms) ← ask n o (.valid P)
  match r with
  | some (.valid true) => say o "valid" "yes"
  | some (.valid false) => say o "valid" "no"; return .bad
  | _ => say o "valid" (late o) ms; return .late
  let (r,ms) ← ask n o (.look P)
  match r with
  | some (.look .invalid) => say o "valid" "no" ms; return .bad
  | some (.look (.small m)) =>
    say o "recursive class" "no" ms
    say o "rank" s!"{noteS m.1}   (below e_0)"
    let t := Ot.ofTm (LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.ofNote m.1)
    canon n P (known t) o
    return known t
  | some (.look (.base D S _)) =>
    say o "recursive class" "yes" ms
    say o "rank" (descS D)
    say o "shortest tape" (if S = P then "the tape itself" else rowsS S "; shortest in the recursive class")
    let k := known (.ep D .z) (.desc D)
    canon n P k o
    return k
  | some (.look .outside) => say o "recursive class" "no" ms; larger n P o
  | _ => say o "recursive class" (late o) ms; larger n P o

/-- Asked only for tapes with a term or in `OrdK`. -/
def theName (n : Cnt) (label : String) (P : Pat) (o : Opts) : IO (Option Walk.CutAddr) := do
  let (r,ms) ← deepen n o (.name · P) 2 24
  match r with
  | some (.name i) => say o label (nameS i) ms; return some i
  | _ => say o label (late o) ms; return none

def order (r : Option Reply) (ms : Nat) (o : Opts) : IO UInt32 := do
  match r with
  | some (.order .lt) => say o "comparison" "less: the rank of the first is smaller" ms; return 0
  | some (.order .eq) => say o "comparison" "equal: the two tapes have the same rank" ms; return 0
  | some (.order .gt) => say o "comparison" "greater: the rank of the first is larger" ms; return 0
  | _ => say o "comparison" (late o) ms; return 3

def covering (n : Cnt) (a b : Known) (o : Opts) : IO UInt32 := do
  match a,b with
  | .desc D _,.desc E _ =>
    let mut c : UInt32 := 0
    for (l,q) in [("first covered by second",Request.cover D E),("second covered by first",Request.cover E D)] do
      let (r,ms) ← ask n o q
      match r with
      | some (.cover b) => say o l (if b then "yes" else "no") ms
      | _ => say o l (late o) ms; c := 3
    return c
  | _,_ => say o "covering" "answered for two tapes of the recursive class only (outside it `cov` is false)"; return 0

/-- A written tape. -/
def written (label : String) (r : Option Reply) (ms : Nat) (o : Opts) : IO UInt32 := do
  match r with
  | some (.made s Q b c) =>
    say o s!"rank of the {label}" (teS s.t)
    say o s!"tape of the {label}" (rowsS Q) ms
    say o "in OrdZ" (if b then "yes" else "no; no tape of OrdZ has this rank")
    if !b then say o "in OrdP" (if c then "yes" else "no; no tape of OrdP has this rank")
    return 0
  | _ => say o s!"tape of the {label}" (late o) ms; return 3

/-- The same for a term of `OrdW`. -/
def writtenW (label : String) (r : Option More.Reply) (ms : Nat) (o : Opts) : IO UInt32 := do
  match r with
  | some (.madeW s q) =>
    say o s!"rank of the {label}" (wtS s)
    match q with
    | some Q => say o s!"tape of the {label}" (rowsS Q) ms; say o "in OrdW" "yes"
    | none => say o s!"tape of the {label}" "none" ms; say o "in OrdW" "no; no tape of OrdW has this rank"
    return 0
  | _ => say o s!"tape of the {label}" (late o) ms; return 3

/-- The exit code when a rank is missing. A tape that is not valid gives 1, whatever is asked. -/
def missing (a b : Known) : UInt32 := match a,b with
  | .bad,_ => 1
  | _,.bad => 1
  | .no,_ => 2
  | _,.no => 2
  | _,_ => 3

def opS : Op → String
  | .sum => "sum"
  | .product => "product"
  | .power => "power"

/-- A term of `OrdW` for a tape with a term. The class contains `OrdZ` and `OrdP` (`ordP_ordW`), so the search ends. -/
def wideOf (n : Cnt) (P : Pat) (k : Known) (o : Opts) : IO (Option WT) := do
  if let .wide s := k then return some s
  let (r,_) ← deepenM n o (.inW · P) 8 64
  return match r with | some (.inW s) => some s | _ => none

/-- A tape of `OrdK` with the same rank, if the tape or its canonical tape is one. -/
def named (n : Cnt) (label : String) (P : Pat) (k : Known) (o : Opts) : IO (Option Pat) := do
  let C : Option Pat ← match k with
    | .inK | .term _ | .desc _ _ => return some P
    | .prod s => match ← ask n o (.canon s) with
      | (some (.made _ C _ _),_) => pure (some C)
      | _ => pure none
    | .wide s => match ← askM n o (.canonW s) with
      | (some (.madeW _ q),_) => pure q
      | _ => pure none
    | _ => pure none
  let some C := C | return none
  let (r,ms) ← deepen n o (.inK · C) 8 64
  match r with
  | some .inK => say o s!"canonical tape of the {label}, class OrdK" "yes" ms; return some C
  | some .no => say o s!"canonical tape of the {label}, class OrdK" "no" ms; return none
  | _ => say o s!"canonical tape of the {label}, class OrdK" (late o) ms; return none

/-- With `--further`: names of the canonical tapes, then the comparison `cmpJ`, which may not end. -/
def goOn (n : Cnt) (P Q : Pat) (a b : Known) (o : Opts) : IO UInt32 := do
  if let some C ← named n "first" P a o then
    if let some D ← named n "second" Q b o then
      let i ← theName n "name of the first rank" C o
      let j ← theName n "name of the second rank" D o
      if let (some i,some j) := (i,j) then
        let (r,ms) ← ask n o (.names i j)
        return ← order r ms o
  let (r,ms) ← deepenM n o (.joint · P Q) 2 8
  order (match r with | some (.order c) => some (.order c) | _ => none) ms o

def two (n : Cnt) (P Q : Pat) (o : Opts) : IO UInt32 := do
  IO.println "first"
  let a ← one n P o
  IO.println "second"
  let b ← one n Q o
  if let some p := o.op then
    match a.term?,b.term? with
    | some s,some t =>
      let (r,ms) ← ask n o (.op p s t)
      return ← written (opS p) r ms o
    | _,_ =>
      if a.hasTerm && b.hasTerm then
        match ← wideOf n P a o,← wideOf n Q b o with
        | some s,some t =>
          let (r,ms) ← askM n o (.opW p s t)
          return ← writtenW (opS p) r ms o
        | _,_ => say o s!"tape of the {opS p}" (late o); return 3
      say o s!"tape of the {opS p}" "written for two tapes with a term for the rank only (OrdZ, OrdP, OrdW)"
      let c := missing a b
      return if c = 1 then 1 else max 2 c
  let fits := fun (k : Known) => k.hasTerm || k matches .inK
  match a.term?,b.term? with
  | some s,some t =>
    let (r,ms) ← ask n o (.order s t)
    let c ← order r ms o
    let d ← if o.cover then covering n a b o else pure 0
    return max c d
  | _,_ =>
    if a.hasTerm && b.hasTerm then
      match ← wideOf n P a o,← wideOf n Q b o with
      | some s,some t =>
        let (r,ms) ← askM n o (.orderW s t)
        return ← order (match r with | some (.order c) => some (.order c) | _ => none) ms o
      | _,_ => say o "comparison" (late o); return 3
    let outer := fun (k : Known) => k matches .prod _ | .wide _
    if fits a && fits b && (outer a || outer b) then
      if o.further then return ← goOn n P Q a b o
      say o "comparison" "not decided: one rank has only a term, the other only a name; --further goes on"
      return 3
    let read := fun (k : Known) => fits k || k matches .inA
    if read a && read b && !(fits a && fits b) then
      say o "comparison" "not decided: one tape is in OrdA only, and has no term and no name here"
      return 3
    if fits a && fits b then
      let i ← theName n "name of the first rank" P o
      let j ← theName n "name of the second rank" Q o
      match i,j with
      | some i,some j =>
        let (r,ms) ← ask n o (.names i j)
        return ← order r ms o
      | _,_ => say o "comparison" "not decided: a name is missing"; return 3
    say o "comparison" "not decided: at least one of the two ranks was not read"
    return missing a b

/-- The rank of a tape as text, without the lines for the classes, and whether the answers show that there is one. `OrdP` is left out, since `OrdW` contains it. -/
def rankRead (n : Cnt) (P : Pat) (o : Opts) : IO (String × Bool) := do
  let o := {o with quiet := true, op := none}
  match ← one n P o with
  | .bad => return ("none; the tape is not valid",false)
  | .term s | .prod s => return (teS s.t,true)
  | .wide s => return (wtS s,true)
  | .desc D _ => return (descS D,true)
  | .inK => return (match ← theName n "" P o with | some i => s!"it has the name {nameS i}" | none => late o,true)
  | .inA => return ("not read; the tape is in OrdA only",true)
  | .no => return ("not read; the tape is outside all classes",false)
  | .late => return (late o,false)

def rankOf (n : Cnt) (P : Pat) (o : Opts) : IO String := return (← rankRead n P o).1

/-- `none`: valid. Otherwise the exit code. `ranks`: lines about the rank follow. The theorems behind them assume that the tape has a rank; if no class shows this, a line says so. -/
def start (n : Cnt) (P : Pat) (o : Opts) (ranks : Bool := true) : IO (Option UInt32) := do
  say o "tape" (rowsS P)
  let (r,ms) ← ask n o (.valid P)
  match r with
  | some (.valid true) =>
    say o "valid" "yes"
    let (s,b) ← rankRead n P o
    say o "rank" s
    if ranks && !b then say o "note" "it was not shown that the tape has a rank; what is said below about its rank holds if it has one"
    return none
  | some (.valid false) => say o "valid" "no"; return some 1
  | _ => say o "valid" (late o) ms; return some 3

def ruleS : LogicUnity.TrackA.Raw.Case → String
  | .zero => "1: two rows, no call, rank 0"
  | .del => "2: one call, without the last row; the same rank"
  | .successor => "3: one call, without the last row; the rank of the tape is one more"
  | .limit => "4: call n for every number n; their ranks are not larger, and the rank is their supremum"
  | .M => "5: one call; the same rank"

/-- `--calls`. -/
def calls (n : Cnt) (P : Pat) (m : Nat) (o : Opts) : IO UInt32 := do
  if let some c ← start n P o then return c
  let (r,ms) ← askM n o (.call 0 P)
  let some (.call c _) := r | say o "rule" (late o) ms; return 3
  say o "rule" (ruleS c) ms
  let m := match c with | .limit => m | .zero => 0 | _ => min 1 m
  let mut code : UInt32 := 0
  for i in [0:m] do
    let (r,ms) ← askM n o (.call i P)
    match r with
    | some (.call _ (some Q)) =>
      say o s!"call {i}" (rowsS Q) ms
      say o s!"rank of call {i}" (← rankOf n Q o)
    | some (.call _ none) => say o s!"call {i}" "not defined" ms
    | _ => say o s!"call {i}" (late o) ms; code := 3
  return code

/-- `--sequence`. -/
def sequence (n : Cnt) (P : Pat) (m : Nat) (o : Opts) : IO UInt32 := do
  if let some c ← start n P o then return c
  let (r,ms) ← askM n o (.chain P)
  match r with
  | some (.chain b) => say o "in the cone of a chain root" (if b then "yes; the sequence is that of `fs` for the rank"
      else "no; the sequence belongs to this tape, and may differ from that of `fs` for the rank") ms
  | _ => say o "in the cone of a chain root" (late o ++ "; if not, the sequence may differ from that of `fs` for the rank") ms
  for i in [0:max m 1] do
    let (r,ms) ← deepenM n o (.member · i P) 8 64
    match r with
    | some (.member .limit Q) =>
      if i < m then
        say o s!"member {i}" (rowsS Q) ms
        say o s!"rank of member {i}" (← rankOf n Q o)
    | some (.member .successor Q) =>
      say o "sequence" "none; the rank is a successor"
      say o "tape of the predecessor" (rowsS Q) ms
      say o "rank of the predecessor" (← rankOf n Q o)
      return 0
    | some (.member _ _) => say o "sequence" "none; the rank is 0" ms; return 0
    | _ => say o s!"member {i}" (late o) ms; return 3
  return 0

/-- `--run`. -/
def runs (n : Cnt) (P : Pat) (k : Nat) (o : Opts) : IO UInt32 := do
  if let some c ← start n P o false then return c
  let (r,ms) ← askM n o (.run o.steps k P)
  let l := s!"run from the counter {k}"
  match r with
  | some (.steps j) => say o l s!"{j} {if j = 1 then "step" else "steps"}, each one counted; the counter ends at {k+j}" ms; return 0
  | some .longer => say o l s!"more than {o.steps} steps; --steps N sets another limit" ms; return 3
  | _ => say o l (late o) ms; return 3

def usage : String := "usage: tape.sh [OPTIONS] [--cover] TAPE [TAPE]
       tape.sh [OPTIONS] --sum | --product | --power TAPE TAPE
       tape.sh [OPTIONS] --write TERM | --write-wide TERM
       tape.sh [OPTIONS] --calls N TAPE        the rule that applies, and the first N calls with their ranks
       tape.sh [OPTIONS] --sequence N TAPE     the first N members of the fundamental sequence along the tape
       tape.sh [OPTIONS] --run K TAPE          the number of steps of the run from the counter K; --steps N: give up after N (default 10000)
       tape.sh [--memory GB] --batch FILE      one question in each line, with its options
Options: --times (ms for each question), --limit SECONDS (for each question; without it a question runs until it is answered, passes the
memory, or you stop the program), --memory GB (for each question, default 6), --further (go on when one rank has
only a term and the other only a name: names of the canonical tapes, then a search that may not end).
A tape: (0,1,2)(0,1,2,3)(0,1,2,3,4,5)/3 ... The step after the slash is needed for rows with 6, 8, ... entries only.
A tape can also be @FILE. A term: numbers, w (omega), e_x, C, S_n(p, q, c), and + * ^ with brackets, such as 'w^(C + 1)*2 + e_0'.
Exit codes: 0 the question has its answer: a rank or a name for one tape, a comparison or a written tape for two, a written tape for
--write or --write-wide (or the answer that no tape of OrdW has the rank), the calls, the members, the length of the run (a class question
before it can still be undecided; its line says so); 1 a tape is not valid, or the input is not readable; 2 a
tape is outside all classes (the other one may be undecided), or has no term for --sum, --product, --power; 3 something was not decided
within the limits and that answer is missing, or a covering question was not decided, or one rank has only a term and the other only a
name, or a tape is in OrdA only, or a run is longer than the limit."

def number (l : String) (s : String) : Except String Nat := match s.toNat? with
  | some n => return n
  | none => throw s!"{l} needs a whole number"

partial def opts : List String → Opts → Except String (Opts × List String)
  | "--limit" :: n :: r, o => match n.toNat? with
    | some n => if n = 0 then throw "the limit must be at least 1 second" else opts r {o with limit := n*1000}
    | none => throw "the limit is a whole number of seconds"
  | "--times" :: r, o => opts r {o with times := true}
  | "--cover" :: r, o => opts r {o with cover := true}
  | "--further" :: r, o => opts r {o with further := true}
  | "--sum" :: r, o => opts r {o with op := some .sum}
  | "--product" :: r, o => opts r {o with op := some .product}
  | "--power" :: r, o => opts r {o with op := some .power}
  | "--calls" :: n :: r, o => do opts r {o with calls := some (← number "--calls" n)}
  | "--sequence" :: n :: r, o => do opts r {o with sequence := some (← number "--sequence" n)}
  | "--run" :: n :: r, o => do opts r {o with runFrom := some (← number "--run" n)}
  | "--steps" :: n :: r, o => do opts r {o with steps := ← number "--steps" n}
  | "--write" :: r, o => return ({o with write := some (" ".intercalate r)},[])
  | "--write-wide" :: r, o => return ({o with writeW := some (" ".intercalate r)},[])
  | a :: r, o => if a.startsWith "--" then throw s!"unknown option {a}" else do
      let (o,l) ← opts r o
      return (o,a::l)
  | [], o => return (o,[])

def load (s : String) : IO (Except String Pat) := do
  if s.startsWith "@" then
    let f : System.FilePath := ⟨(s.drop 1).toString⟩
    if ← f.pathExists then return parse (← IO.FS.readFile f) else return .error s!"no file {f}"
  return parse s

/-- A message for the error output; `tape.sh` prints it there. -/
def complain (s : String) : IO Unit := (s.splitOn "\n").forM fun l => mark s!"err {l}"

/-- One question. Errors of the input go to `err`. -/
def run (args : List String) (dead : List Nat) (err : String → IO Unit) : IO UInt32 := do
  let n ← IO.mkRef 1
  match opts args {dead := dead, mem := (← IO.getEnv "TAPE_MEMORY").getD "6"} with
  | .error e => err s!"{e}\n{usage}"; return 1
  | .ok (o,l) =>
    if let some s := o.write then
      match l,readTerm s with
      | [],.ok e =>
        say o "read as" (txS 0 e)
        let (r,ms) ← ask n o (.write e)
        return ← written "term" r ms o
      | [],.error e => err s!"cannot read the term: {e}"; return 1
      | _,_ => err usage; return 1
    if let some s := o.writeW then
      match l,readText s with
      | [],.ok e =>
        say o "read as" (tyS 0 e)
        let some t := e.nt | err "cannot read the term: in S_n(p, q, c) the first two arguments must be epsilon numbers from C on"; return 1
        let (r,ms) ← askM n o (.writeW t)
        return ← writtenW "term" r ms o
      | [],.error e => err s!"cannot read the term: {e}"; return 1
      | _,_ => err usage; return 1
    let mut ps : List Pat := []
    for s in l do
      match ← load s with
      | .ok P => ps := ps ++ [P]
      | .error e => err s!"cannot read the tape: {e}"; return 1
    match o.calls,o.sequence,o.runFrom with
    | none,none,none => pure ()
    | c,s,k =>
      match ps,o.op,o.cover,c,s,k with
      | [P],none,false,some m,none,none => return ← calls n P m o
      | [P],none,false,none,some m,none => return ← sequence n P m o
      | [P],none,false,none,none,some k => return ← runs n P k o
      | _,_,_,_,_,_ => err usage; return 1
    match ps,o.op with
    | [P],none => match ← one n P o with
      | .bad => return 1
      | .no => return 2
      | .late => return 3
      | .inK => return if (← theName n "name of the rank" P o).isSome then 0 else 3
      | .inA => say o "name of the rank" "none; the rank exists, but the tool has no program for it on the rest of OrdA"; return 3
      | _ => return 0
    | [P,Q],_ => two n P Q o
    | _,_ => err usage; return 1

/-- One question in each line from line `first` on; empty lines and lines that begin with `#` are left out. `dead` is for line `first`. -/
def batch (file : String) (first : Nat) (dead : List Nat) : IO Unit := do
  let mut i := 0
  let mut dead := dead
  for l in (← IO.FS.readFile ⟨file⟩).splitOn "\n" do
    i := i+1
    let ws := (l.splitOn " ").filter (· ≠ "")
    if i < first || ws.isEmpty || l.startsWith "#" then continue
    mark s!"line {i}"
    IO.println s!"== {l}"
    let c ← run ws dead IO.println
    dead := []
    mark s!"code {c}"

/-- The arguments are written by `tape.sh`: `one DEAD ARG…` or `batch DEAD FIRST FILE`, with `DEAD` a list `0,3,5`. -/
def main (args : List String) : IO Unit := do
  let nums := fun (s : String) => (s.splitOn ",").filterMap String.toNat?
  match args with
  | ["batch",d,k,f] => batch f (k.toNat?.getD 1) (nums d)
  | "one" :: d :: a => mark s!"code {← run a (nums d) complain}"
  | _ => complain usage; mark "code 1"
  (← IO.getStdout).flush
  IO.Process.exit 0

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli
