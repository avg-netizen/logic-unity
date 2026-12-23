import re
s=open('ToolMain.lean').read()
def rep(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
rep("import LogicUnity.CrossRepo.RoadCrossRootTool\n","import LogicUnity.CrossRepo.RoadCrossRootToolMore\n")
rep("# The command-line front end of `RoadCrossRootTool`","# The command-line front end of `RoadCrossRootTool` and `RoadCrossRootToolMore`")
rep("every answer comes from `Tool.answer` (`answer_means`).","every answer comes from `Tool.More.answer` (`Tool.More.answer_means`; for the first\nquestions this is `Tool.answer`, `Tool.answer_means`).")
rep("open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack\n","open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack\nopen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide.Ask (WT Ty)\n")
i=s.index("/-! ## Reading and writing typed terms -/"); j=s.index("/-! ## Questions -/")
s=s[:i]+'''mutual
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

'''+s[j:]
rep('''  write : Option String := none
''','''  write : Option String := none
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
''')
rep('''def deepen (n : Cnt) (o : Opts) (q : Nat → Request) (step k : Nat) : IO (Option Reply × Nat) := do''',
'''def deepenM (n : Cnt) (o : Opts) (q : Nat → More.Request) (step k : Nat) : IO (Option More.Reply × Nat) := do''')
rep("  let mut r := Reply.more\n","  let mut r := More.Reply.more\n")
rep("fun _ => answer (q j))\n    if r matches .more then","fun _ => More.answer (q j))\n    if r matches .more | .old .more then")
rep("there is one (`wide_halts`, `inK_halts`, `inP_halts`).","there is one (`wide_halts`, `inK_halts`, `inP_halts`, `inW_halts`, `inA_halts`).")
rep('''def ask (n : Cnt) (o : Opts) (q : Request) : IO (Option Reply × Nat) := deepen n o (fun _ => q) 2 1
''','''/-- A question of `Tool.answer`. -/
def deepen (n : Cnt) (o : Opts) (q : Nat → Request) (step k : Nat) : IO (Option Reply × Nat) := do
  let (r,ms) ← deepenM n o (fun k => .old (q k)) step k
  return (match r with | some (.old r) => some r | _ => none,ms)

def ask (n : Cnt) (o : Opts) (q : Request) : IO (Option Reply × Nat) := deepen n o (fun _ => q) 2 1
def askM (n : Cnt) (o : Opts) (q : More.Request) : IO (Option More.Reply × Nat) := deepenM n o (fun _ => q) 2 1
''')
rep('''def say (o : Opts) (label text : String) (ms : Option Nat := none) : IO Unit := do
''','''def say (o : Opts) (label text : String) (ms : Option Nat := none) : IO Unit := do
  if o.quiet then return
''')
rep('''  | inK                 -- in `OrdK`; the rank has a name only
''','''  | wide (s : WT)       -- the rank, as a term of `OrdW`
  | inK                 -- in `OrdK`; the rank has a name only
  | inA                 -- in `OrdA` only
''')
rep('''/-- `ntOf` answers on''','''/-- Has it a term? -/
def Known.hasTerm (k : Known) : Bool := k.term?.isSome || k matches .wide _

/-- `ntOf` answers on''')
rep('''  let some s := k.term? | return
''','''  if o.quiet then return
  let some s := k.term? | return
''')
rep('''/-- The larger classes, for a valid tape''','''/-- The same for a tape with a term of `OrdW`. -/
def canonW (n : Cnt) (P : Pat) (s : WT) (o : Opts) : IO Unit := do
  if o.quiet then return
  let (r,ms) ← askM n o (.canonW s)
  match r with
  | some (.madeW _ (some C)) => say o "canonical tape" (if C = P then "the tape itself" else rowsS C "; not always the shortest") ms
  | _ => say o "canonical tape" (late o) ms

/-- A name for a tape of `OrdA`. The search may not end. -/
def theNameA (n : Cnt) (label : String) (P : Pat) (o : Opts) : IO (Option Walk.CutAddr) := do
  let (r,ms) ← deepenM n o (.nameA · P) 2 24
  match r with
  | some (.name i) => say o label (nameS i) ms; return some i
  | _ => say o label (late o) ms; return none

/-- The larger classes, for a valid tape''')
rep('''the tape is not found in `OrdK`, or if a term is needed for a sum, a product or a power. -/''','''the tape is not found in `OrdK`, or if a term is needed for a sum, a product or a power. Then `OrdW`, and `OrdA` if no term is needed; these contain `OrdP` and `OrdK`. -/''')
i=s.index("  return match r',r'' with\n"); j=s.index("def one (n : Cnt)")
s=s[:i]+'''  let (w,ms) ← deepenM n o (.inW · P) 8 64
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

'''+s[j:]
rep('''/-- The exit code when a rank is missing.''','''/-- The same for a term of `OrdW`. -/
def writtenW (label : String) (r : Option More.Reply) (ms : Nat) (o : Opts) : IO UInt32 := do
  match r with
  | some (.madeW s q) =>
    say o s!"rank of the {label}" (wtS s)
    match q with
    | some Q => say o s!"tape of the {label}" (rowsS Q) ms; say o "in OrdW" "yes"
    | none => say o s!"tape of the {label}" "none" ms; say o "in OrdW" "no; no tape of OrdW has this rank"
    return 0
  | _ => say o s!"tape of the {label}" (late o) ms; return 3

/-- The exit code when a rank is missing.''')
rep('''def two (n : Cnt) (P Q : Pat)''','''/-- A term of `OrdW` for a tape with a term. The class contains `OrdZ` and `OrdP` (`ordP_ordW`), so the search ends. -/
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

def two (n : Cnt) (P Q : Pat)''')
rep('''    | _,_ =>
      say o s!"tape of the {opS p}" "written for two tapes with a term for the rank only (OrdZ, OrdP)"
''','''    | _,_ =>
      if a.hasTerm && b.hasTerm then
        match ← wideOf n P a o,← wideOf n Q b o with
        | some s,some t =>
          let (r,ms) ← askM n o (.opW p s t)
          return ← writtenW (opS p) r ms o
        | _,_ => say o s!"tape of the {opS p}" (late o); return 3
      say o s!"tape of the {opS p}" "written for two tapes with a term for the rank only (OrdZ, OrdP, OrdW)"
''')
rep('''  let fits := fun (k : Known) => k.term?.isSome || k matches .inK
''','''  let fits := fun (k : Known) => k.hasTerm || k matches .inK
''')
rep('''    let outer := fun (k : Known) => k matches .prod _
    if fits a && fits b && (outer a || outer b) then
      say o "comparison" "not decided: one rank has only a term, the other only a name"
      return 3
''','''    if a.hasTerm && b.hasTerm then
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
      if o.further then return ← goOn n P Q a b o
      say o "comparison" "not decided: a tape of OrdA has no term and no name here; --further goes on, and may not end"
      return 3
''')
i=s.index("def usage : String"); j=s.index("def load (s : String)")
s=s[:i]+'''/-- The rank of a tape as text, without the lines for the classes. -/
def rankOf (n : Cnt) (P : Pat) (o : Opts) : IO String := do
  let o := {o with quiet := true, op := none}
  match ← one n P o with
  | .bad => return "none; the tape is not valid"
  | .term s | .prod s => return teS s.t
  | .wide s => return wtS s
  | .desc D _ => return descS D
  | .inK => return match ← theName n "" P o with | some i => s!"it has the name {nameS i}" | none => late o
  | .inA => return "not read; the tape is in OrdA only"
  | .no => return "not read; the tape is outside all classes"
  | .late => return late o

/-- `none`: valid. Otherwise the exit code. -/
def start (n : Cnt) (P : Pat) (o : Opts) : IO (Option UInt32) := do
  say o "tape" (rowsS P)
  let (r,ms) ← ask n o (.valid P)
  match r with
  | some (.valid true) => say o "valid" "yes"; say o "rank" (← rankOf n P o); return none
  | some (.valid false) => say o "valid" "no"; return some 1
  | _ => say o "valid" (late o) ms; return some 3

def ruleS : LogicUnity.TrackA.Raw.Case → String
  | .zero => "1: two rows, no call, rank 0"
  | .del => "2: one call, without the last row; the same rank"
  | .successor => "3: one call, without the last row; the rank is one more"
  | .limit => "4: call n for every number n; their ranks are not larger, and the rank is their supremum"
  | .M => "5: one call; the same rank"

/-- `--calls`. -/
def calls (n : Cnt) (P : Pat) (m : Nat) (o : Opts) : IO UInt32 := do
  if let some c ← start n P o then return c
  let (r,ms) ← askM n o (.call 0 P)
  let some (.call c _) := r | say o "rule" (late o) ms; return 3
  say o "rule" (ruleS c) ms
  let m := match c with | .limit => m | .zero => 0 | _ => min 1 m
  let mut code := 0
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
  if let some c ← start n P o then return c
  let (r,ms) ← askM n o (.run o.steps k P)
  let l := s!"run from the counter {k}"
  match r with
  | some (.steps j) => say o l s!"{j} steps, each of them counted; the counter ends at {k+j}" ms; return 0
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
memory, or you stop the program), --memory GB (for each question, default 6), --further (go on with a name for a tape of OrdA and with a
comparison of a term and a name; these searches may not end).
A tape: (0,1,2)(0,1,2,3)(0,1,2,3,4,5)/3 ... The step after the slash is needed for rows with 6, 8, ... entries only.
A tape can also be @FILE. A term: numbers, w (omega), e_x, C, S_n(p, q, c), and + * ^ with brackets, such as 'w^(C + 1)*2 + e_0'.
Exit codes: 0 the question has its answer: a rank or a name for one tape, a comparison or a written tape for two, a written tape for
--write or --write-wide (or the answer that no tape of OrdW has the rank), the calls, the members, the length of the run (a class question
before it can still be undecided; its line says so); 1 a tape is not valid, or the input is not readable; 2 a
tape is outside all classes (the other one may be undecided), or has no term for --sum, --product, --power; 3 something was not decided
within the limits and that answer is missing, or a covering question was not decided, or one rank has only a term and the other only a
name, or a tape is in OrdA only and has no name yet, or a run is longer than the limit."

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

'''+s[j:]
rep('''    let mut ps : List Pat := []
''','''    if let some s := o.writeW then
      match l,readText s with
      | [],.ok e =>
        say o "read as" (tyS 0 e)
        let some t := e.nt | err "cannot read the term: in S_n(p, q, c) the first two arguments must be epsilon numbers from C on"; return 1
        let (r,ms) ← askM n o (.writeW t)
        return ← writtenW "term" r ms o
      | [],.error e => err s!"cannot read the term: {e}"; return 1
      | _,_ => err usage; return 1
    let mut ps : List Pat := []
''')
rep('''    match ps,o.op with
''','''    match o.calls,o.sequence,o.runFrom with
    | none,none,none => pure ()
    | c,s,k =>
      match ps,o.op,o.cover,c,s,k with
      | [P],none,false,some m,none,none => return ← calls n P m o
      | [P],none,false,none,some m,none => return ← sequence n P m o
      | [P],none,false,none,none,some k => return ← runs n P k o
      | _,_,_,_,_,_ => err usage; return 1
    match ps,o.op with
''')
rep('''      | .inK => return if (← theName n "name of the rank" P o).isSome then 0 else 3
''','''      | .inK => return if (← theName n "name of the rank" P o).isSome then 0 else 3
      | .inA =>
        if o.further then return if (← theNameA n "name of the rank" P o).isSome then 0 else 3
        say o "name of the rank" "not asked; --further looks for one, and may not end"
        return 3
''')
open('ToolMain.lean','w').write(s)
