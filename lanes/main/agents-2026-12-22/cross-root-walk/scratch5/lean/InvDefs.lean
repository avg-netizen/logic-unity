import LogicUnity.CrossRepo.RoadCrossRootWalkParseComplete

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

end LogicUnity.CrossRepo.RoadCrossRoot.Walk
