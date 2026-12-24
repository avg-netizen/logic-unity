import LogicUnity.CrossRepo.RoadCrossRootSevenRows
/-! Sort.lean: the valid tapes over the stem with linked rows, by what brings them in. A program, not proved. Argument: number of rows of the tape. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawStableFrontier LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def leafU (U : T) : Bool := Wide.leafBF U || wideKB U
/-- Is U in the closure of the leaves? `adv`: with the epsilon jump; `bk`: with going back over rule 5. -/
partial def blkE (adv bk : Bool) (fuel : ℕ) (U : T) : Bool := Id.run do
  if U.isEmpty then return true
  if leafU U then return true
  if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then if blkE adv bk fuel U.dropLast then return true
  if adv then
    let V := U.dropLast.dropLast
    if V ≠ [] ∧ U = BOPath.Above.Product.advance V then if blkE adv bk fuel V then return true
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
/-- The tape: follow the unary calls until the rows after the stem are such a block. -/
partial def tapeE (adv bk : Bool) (n : ℕ) (P : T) : Bool :=
  if P.length < 3 then true else if (P.take 3 = st ∧ (P.drop 3).all formOK ∧ stableOK P ∧ blkE adv bk 12 (P.drop 3)) then true
  else if n = 0 ∨ P.length > 40 then false else match childOf P with
    | some Q => tapeE adv bk (n-1) Q
    | none => false
def ext (P : T) : List T := ((rowsAt (P.length+1)).filter fun r => formOK r).map fun r => P ++ [r]
def sh (P : T) : String := " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def cs (P : T) : String := match Raw.case P with | .zero => "0" | .del => "2" | .successor => "3" | .M => "5" | .limit => "4"
def _root_.main (a : List String) : IO Unit := do
  let n := (a.getD 0 "7").toNat!
  let mut L : List T := [st]
  for _ in List.range (n-3) do L := L.flatMap ext
  let mut c : Std.HashMap String ℕ := {}
  for P in L do
    let k := match askB leafAT 8 P with
      | some true => "in"
      | o => (if o.isSome then "out" else "open") ++ (if tapeE false true 12 P then " back" else if tapeE true false 12 P then " jump" else if tapeE true true 12 P then " back+jump" else " rest")
        ++ (if stableOK P then "" else " unstable")
    c := c.insert k (c.getD k 0 + 1)
    if k ≠ "in" then IO.println s!"{k} | case {cs P} | {sh P}"
  IO.println s!"{n} rows, {L.length} tapes: {c.toList}"
