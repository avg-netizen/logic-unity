import LogicUnity.CrossRepo.RoadCrossRootSevenRows
/-! Sort.lean: the valid tapes over the stem with linked rows, by what brings them in. A program, not proved. Argument: number of rows of the tape. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawStableFrontier LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def leafU (U : T) : Bool := Wide.leafBF U || wideKB U
def stub' (j : ℕ) : List ℕ × ℕ := ([3,4,j,j+1],1)
mutual
/-- V read over A as a word of steps: self-powers, products, powers with parts in the closure. -/
partial def word (bk : Bool) (fuel : ℕ) (A V : T) : Bool := Id.run do
  if V.isEmpty then return true
  for i in List.range V.length do
    let W := V.take (i+1)
    let R := V.drop (i+1)
    let d := A.length
    let B := unlayer 0 d W
    let C := unlayer 1 d W
    if (W = [stub' (d+4)]) || (decide (A++W = product A B) && blkE true bk fuel B) || (decide (A++W = layer 1 A C) && blkE true bk fuel C) then
      if word bk fuel (A++W) R then return true
  return false
partial def blkE (adv bk : Bool) (fuel : ℕ) (U : T) : Bool := Id.run do
  if U.isEmpty then return true
  if leafU U then return true
  if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then if blkE adv bk fuel U.dropLast then return true
  if adv then
    for i in List.range U.dropLast.length do
      let A := U.take i
      let V := U.dropLast.drop i
      if 0 < i ∧ U = closeAt A V then if blkE adv bk fuel A && word bk fuel A V then return true
  for i in List.range U.length do
    if 0 < i then
      let A := U.take i
      let B := unlayer 0 i (U.drop i)
      let C := unlayer 1 i (U.drop i)
      let p := decide (U = product A B)
      let q := decide (U = layer 1 A C)
      if (p || q) && blkE adv bk fuel A then
        if p && blkE adv bk fuel B then return true
        if q && blkE adv bk fuel C then return true
  if bk ∧ 0 < fuel ∧ U.length < 40 then
    if stableOK (st++U) then
      match childOf (st++U) with
      | some Q => if Q.take 3 = st ∧ (Q.drop 3).all formOK ∧ Raw.case (st++U) = .M then return blkE adv bk (fuel-1) (Q.drop 3)
      | none => pure ()
  return false
end
/-- The tape: follow the unary calls until the rows after the stem are such a block. -/
partial def tapeE (adv bk : Bool) (n : ℕ) (P : T) : Bool :=
  if P.length < 3 then true else if (P.take 3 = st ∧ (P.drop 3).all formOK ∧ stableOK P ∧ blkE adv bk 12 (P.drop 3)) then true
  else if n = 0 ∨ P.length > 40 then false else match childOf P with
    | some Q => tapeE adv bk (n-1) Q
    | none => false
def toLim : ℕ → T → String
  | 0, _ => "?"
  | n+1, P => match childOf P with | some Q => if Q.length > 60 then "long" else toLim n Q | none => " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def ext (P : T) : List T := ((rowsAt (P.length+1)).filter fun r => formOK r).map fun r => P ++ [r]
def sh (P : T) : String := " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def cs (P : T) : String := match Raw.case P with | .zero => "0" | .del => "2" | .successor => "3" | .M => "5" | .limit => "4"

def shw (P : T) : String := " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString))
partial def tr : ℕ → T → IO Unit
  | 0, _ => IO.println "   ..."
  | n+1, P => do
    IO.println s!"   {cs P} {if stableOK P then "" else "(unstable) "}{shw P}{if P.take 3 = st ∧ (P.drop 3).all formOK ∧ stableOK P ∧ leafU (P.drop 3) then "   LEAF" else ""}{if P.take 3 = st ∧ (P.drop 3).all formOK ∧ stableOK P ∧ blkE true true 12 (P.drop 3) then "   E" else ""}"
    match childOf P with
    | some Q => tr n Q
    | none => pure ()
def _root_.main (_ : List String) : IO Unit := do
  for P in [st].flatMap ext |>.flatMap ext |>.flatMap ext do
    IO.println s!"{shw P}: {if askB leafAT 8 P = some true then "in" else "not in"}"
    tr 8 P
