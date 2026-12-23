import re
D='lean/LogicUnity/CrossRepo/RoadCrossRootTool'
def sub(f,pairs):
    s=open(f).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,s.count(a),a[:80])
        s=s.replace(a,b)
    open(f,'w').write(s)
t=open('lanes/main/agents-2026-12-23/audit-11/scratch/T1.lean').read()
calls=t[t.index('/-- **What the rule says'):t.index('/-- **The counter at the end**')]
count=t[t.index('/-- **The counter at the end**'):t.index('end Tool')]
sub(D+'Run.lean',[
 ('/-! ## The sequence -/',calls+'/-! ## The sequence -/'),
 ('theorem Stops.steps (h',count+'\ntheorem Stops.steps (h'),
 ('* `call_rank`: how the rank of a call and the rank of the tape are related.','* `call_rank`, `calls_of_rank`: how the ranks of the calls and the rank of the tape are related. Both have the hypothesis that the tape has a rank; it is open whether every valid tape has one.'),
])
sub(D+'More.lean',[
 ("(c = .del ∨ c = .M → y = x) ∧ (c = .successor → x = y+1) ∧ (c = .limit → y ≤ x)\n","(c = .del ∨ c = .M → y = x) ∧ (c = .successor → x = y+1) ∧ (c = .limit → y ≤ x)) ∧ ∀ x, HasRankRaw P x → CallsOf P x\n"),
 ("Raw.case P = c ∧ rawStep P i = q ∧ ∀ Q x y, q = some Q","Raw.case P = c ∧ rawStep P i = q ∧ (∀ Q x y, q = some Q"),
 ("j ≤ L ∧ Stops P k j ∧ ∀ r","j ≤ L ∧ Stops P k j ∧ ((rstep 1 1)^[j] (P,k)).2 = k+j ∧ ∀ r"),
 ("exact ⟨rfl,rfl,fun Q x y e r s => call_rank r e s⟩","exact ⟨rfl,rfl,fun Q x y e r s => call_rank r e s,fun x r => calls_of_rank r⟩"),
 ("exact ⟨(runL_some h).1,(runL_some h).2,runL_steps h⟩","exact ⟨(runL_some h).1,(runL_some h).2,(runL_some h).2.counter,runL_steps h⟩"),
])
sub(D+'Main.lean',[
 ("def parse (s : String) : Except String Pat := do\n","""/-- White space between two digits: `1 2` is not read as `12`. -/
def glued (cs : List Char) : Bool := go false false cs
where go (digit gap : Bool) : List Char → Bool
  | [] => false
  | c :: r => if c.isWhitespace then go digit true r else (digit && gap && c.isDigit) || go c.isDigit false r

def parse (s : String) : Except String Pat := do
  if glued s.toList then throw "white space between two digits"
"""),
 ("def readText (s : String) : Except String Ty := do\n","def readText (s : String) : Except String Ty := do\n  if glued s.toList then throw \"white space between two digits\"\n"),
 ("""/-- The rank of a tape as text, without the lines for the classes. `OrdP` is left out, since `OrdW` contains it. -/
def rankOf (n : Cnt) (P : Pat) (o : Opts) : IO String := do""","""/-- The rank of a tape as text, without the lines for the classes, and whether the answers show that there is one. `OrdP` is left out, since `OrdW` contains it. -/
def rankRead (n : Cnt) (P : Pat) (o : Opts) : IO (String × Bool) := do"""),
 ("""  | .bad => return "none; the tape is not valid"
  | .term s | .prod s => return teS s.t
  | .wide s => return wtS s
  | .desc D _ => return descS D
  | .inK => return match ← theName n "" P o with | some i => s!"it has the name {nameS i}" | none => late o
  | .inA => return "not read; the tape is in OrdA only"
  | .no => return "not read; the tape is outside all classes"
  | .late => return late o
""","""  | .bad => return ("none; the tape is not valid",false)
  | .term s | .prod s => return (teS s.t,true)
  | .wide s => return (wtS s,true)
  | .desc D _ => return (descS D,true)
  | .inK => return (match ← theName n "" P o with | some i => s!"it has the name {nameS i}" | none => late o,true)
  | .inA => return ("not read; the tape is in OrdA only",true)
  | .no => return ("not read; the tape is outside all classes",false)
  | .late => return (late o,false)

def rankOf (n : Cnt) (P : Pat) (o : Opts) : IO String := return (← rankRead n P o).1
"""),
 ("""/-- `none`: valid. Otherwise the exit code. -/
def start (n : Cnt) (P : Pat) (o : Opts) : IO (Option UInt32) := do""","""/-- `none`: valid. Otherwise the exit code. `ranks`: lines about the rank follow. The theorems behind them assume that the tape has a rank; if no class shows this, a line says so. -/
def start (n : Cnt) (P : Pat) (o : Opts) (ranks : Bool := true) : IO (Option UInt32) := do"""),
 ("""  | some (.valid true) => say o "valid" "yes"; say o "rank" (← rankOf n P o); return none
""","""  | some (.valid true) =>
    say o "valid" "yes"
    let (s,b) ← rankRead n P o
    say o "rank" s
    if ranks && !b then say o "note" "it was not shown that the tape has a rank; what is said below about its rank holds if it has one"
    return none
"""),
 ("  if let some c ← start n P o then return c\n  let (r,ms) ← askM n o (.run o.steps k P)","  if let some c ← start n P o false then return c\n  let (r,ms) ← askM n o (.run o.steps k P)"),
])
sub('lanes/main/agents-2026-12-23/tape-tool/tape.sh',[
 ("      \"$M\"ask\\ *) s=${s#* }; q=${s% *}; ms=${s#* }; end=","      \"$M\"ask\\ *) s=${s#* }; q=${s% *}; ms=${s#* }; [ \"$q\" -lt \"${dead##*,}\" ] && ms=0   # answered before; asked again without the clock\n        end="),
])
