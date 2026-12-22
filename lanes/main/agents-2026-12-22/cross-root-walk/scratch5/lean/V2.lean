import LogicUnity.CrossRepo.RoadCrossRootWalkParseComplete
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc

/-- The row is a node: its first entry is 0. -/
def isNode (r : Row × ℕ) : Bool := r.1.head? == some 0

def hdK : List Bool := [true,false,false,false,true]
def mvK : List Bool := [false,true,false,true,false,true,false]
def blK : List Bool := [false,true,false,true,false,true]

/-- `n` copies. -/
def reps : ℕ → List Bool → List Bool
  | 0, _ => []
  | n+1, ks => reps n ks ++ ks

/-- The kinds of the rows of an image. -/
def kindsOf : Src → List Bool
  | .seed => hdK
  | .mv p q => hdK ++ reps ((Src.lv4 p).getD 0 + 1) mvK ++
      reps (Src.ht4 (.mv p q)) (blK ++ kindsOf p ++ [false]) ++ (blK ++ kindsOf p ++ kindsOf q)

def countMv : ℕ → List Bool → ℕ
  | 0, _ => 0
  | f+1, ks => if mvK <+: ks then countMv f (ks.drop 7) + 1 else 0

def countBl (lp : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | f+1, ks => if ks[6+lp]? = some false then countBl lp f (ks.drop (7+lp)) + 1 else 0

/-- **The structural inverse of the image**, on the kinds of the rows: the source and the
number of rows of its image. -/
def unK : ℕ → List Bool → Option (Src × ℕ)
  | 0, _ => none
  | f+1, ks =>
    if hdK <+: ks then
      if countMv ks.length (ks.drop 5) = 0 then some (.seed,5)
      else
        (unK f (ks.drop (5 + 7 * countMv ks.length (ks.drop 5) + 6))).bind fun r₁ =>
          (unK f (ks.drop (5 + 7 * countMv ks.length (ks.drop 5) +
            countBl r₁.2 ks.length (ks.drop (5 + 7 * countMv ks.length (ks.drop 5))) * (7 + r₁.2)
              + 6 + r₁.2))).bind fun r₂ =>
            some (.mv r₁.1 r₂.1,5 + 7 * countMv ks.length (ks.drop 5) +
              countBl r₁.2 ks.length (ks.drop (5 + 7 * countMv ks.length (ks.drop 5))) * (7 + r₁.2)
                + 6 + r₁.2 + r₂.2)
    else none

/-- The index letter after the step at slot `j`, read from the rows. -/
def letterS (j : ℕ) (L : ℕ → Pat) (rows : Pat) : Option Src :=
  (unK rows.length ((rows.drop (L j).length).map isNode)).bind fun r =>
    if r.1.lv4.isSome = true ∧ Product.placed L (LX r.1) j <+: rows then some r.1 else none

/-- The parser of the word with no scan over sources. -/
def parseS (L : ℕ → Pat) : ℕ → ℕ → Pat → List Item → Option (SegE (Option Src))
  | 0,_,_,_ => none
  | f+1,j,rows,stack =>
    match rows with
    | [] => finishItems stack
    | r::rest =>
      if L j <+: rows then
        match letterS j L rows with
        | some s => parseS L f (j + (Product.placed L (LX s) j).length)
            (rows.drop (Product.placed L (LX s) j).length) ((j,.atom (some s))::stack)
        | none => parseS L f (j + (L j).length) (rows.drop (L j).length) ((j,.atom none)::stack)
      else
        match capRow r j with
        | some j₀ =>
          match closeItems j₀ stack with
          | some (w,st) => parseS L f (j+1) rest ((j₀,.cap w)::st)
          | none => none
        | none => none

/-- The sources of the step, read from the first step of the segment. -/
def stepS (seg : Pat) : Option (Src × Src) :=
  (unK seg.length ((seg.drop 6).map isNode)).bind fun r₁ =>
    (unK seg.length ((seg.drop (6 + r₁.2)).map isNode)).map fun r₂ => (r₁.1,r₂.1)

abbrev W := SegE (Option Src)
def wstr : W → String
  | .atom none => "s"
  | .atom (some x) => "x" ++ toString x.code
  | .cat a b => "(" ++ wstr a ++ wstr b ++ ")"
  | .rep a m => wstr a ++ "^" ++ toString (m+1)
  | .cap a => "cap(" ++ wstr a ++ ")"
def atoms : List W :=
  .atom none :: ((List.range 4).filterMap fun c =>
    let s := Src.ofNat c c
    if s.lv4.isSome then some (.atom (some s)) else none)
/-- words with exactly `n` nodes, given the lists for smaller sizes (index = size - 1) -/
def nextLevel (lv : Array (List W)) : List W :=
  let n := lv.size                      -- building size n+1
  let last := lv.getD (n-1) []
  let unary := last.map .cap ++ last.map (fun a => .rep a 0) ++ last.map (fun a => .rep a 1)
  let bin := (List.range (n-1)).flatMap fun i =>           -- sizes (i+1) + (n-1-i) + 1 = n+1
    (lv.getD i []).flatMap fun a => (lv.getD (n-2-i) []).map fun b => .cat a b
  unary ++ bin
def levels (N : ℕ) : Array (List W) :=
  (List.range (N-1)).foldl (fun lv _ => lv.push (nextLevel lv)) #[atoms]

def srcs (B M : ℕ) : List Src :=
  (List.range B).filterMap fun c =>
    let s := Src.ofNat c c
    if s.lv4.isSome && decide ((Src.im4 epsStep s).length ≤ M) then some s else none
def tails : List (List Bool) :=
  [[],[true],[false,false,true],[false,true,false,true,false,true,true],[false,true,false,true,false,true]]
def okSrc (s : Src) : Bool :=
  let ks := (Src.im4 epsStep s).map isNode
  decide (ks = kindsOf s) &&
  tails.all (fun t => decide (unK (ks ++ t).length (ks ++ t) = some (s,ks.length))) &&
  decide (unK ks.length (((Product.placed (gStep .seed .seed) (Src.im4 epsStep s) 30).drop
      (gStep .seed .seed 30).length).map isNode) = some (s,ks.length))
def srcTest (B M : ℕ) : String :=
  let l := srcs B M
  let bad := l.filter fun s => !(okSrc s)
  "sources " ++ toString l.length ++ " codes " ++ toString (l.map Src.code) ++ " lengths " ++
    toString (l.map fun s => (Src.im4 epsStep s).length) ++ " failures " ++ toString (bad.map Src.code)
def checkS (p q : Src) (j : ℕ) (e : W) : Bool :=
  let L := gStep p q
  let S := e.den (advAtoms L LX) j
  decide (stepS S = some (p,q)) &&
  match parseS L (S.length + 1) j S [] with
  | some e' => decide (e'.den (advAtoms L LX) j = S)
  | none => false
def runTestS (p q : Src) (N : ℕ) : String :=
  let lv := levels N
  let all := lv.toList.flatten
  let bad := all.filter fun e => !(checkS p q 30 e)
  "sizes " ++ toString (lv.toList.map List.length) ++ " total " ++ toString all.length
    ++ " failures " ++ toString bad.length ++ " " ++ toString ((bad.take 8).map wstr)
#eval IO.println ("images: " ++ srcTest 400 4000)
#eval IO.println ("step (seed,seed), up to 4 nodes: " ++ runTestS .seed .seed 4)
#eval IO.println ("step (mv seed seed,seed), up to 4 nodes: " ++ runTestS (.mv .seed .seed) .seed 4)
#eval IO.println ("step (seed,mv seed seed), up to 3 nodes: " ++ runTestS .seed (.mv .seed .seed) 3)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
