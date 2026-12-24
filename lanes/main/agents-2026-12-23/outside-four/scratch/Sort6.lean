import LogicUnity.CrossRepo.RoadCrossRootSevenRows
/-! Sort.lean: the valid tapes over the stem with linked rows, by what brings them in. A program, not proved. Argument: number of rows of the tape. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawStableFrontier LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm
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
    if 2 < W.length then
      let X := W.dropLast.dropLast
      if A++W = closeAt (A++X) [nodeRow (slot A) (slot (A++X))] then if word bk fuel A X then if word bk fuel (A++W) R then return true
    if bk ∧ 0 < fuel ∧ (A++W).length < 40 ∧ Raw.case (st++A++W) = .M ∧ stableOK (st++A++W) then
      match childOf (st++A++W) with
      | some Q => if Q.take (st++A).length = st++A ∧ (st++A).length < Q.length ∧ (Q.drop 3).all formOK then
          if word bk (fuel-1) A (Q.drop (st++A).length) then if word bk fuel (A++W) R then return true
      | none => pure ()
    if 1 < W.length ∧ A++W = closeAt A W.dropLast then if word bk fuel A W.dropLast then if word bk fuel (A++W) R then return true
  return false
partial def blkE (adv bk : Bool) (fuel : ℕ) (U : T) : Bool := Id.run do
  if 11 < U.length then return false
  if U.isEmpty then return true
  if leafU U then return true
  if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then if blkE adv bk fuel U.dropLast then return true
  if adv then
    for i in List.range U.length do
      let A := U.take i
      if 0 < i then if blkE adv bk fuel A && word bk fuel A (U.drop i) then return true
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
def lim : ℕ → T → Option T
  | 0, _ => none
  | n+1, P => match childOf P with | some Q => if Q.length > 60 then none else lim n Q | none => some P
/-- Why a tape is left: look at its first limit tape and read the closing row as closeAt A V. -/
def why (P : T) : String := match lim 200 P with
  | none => "no limit tape within the budget"
  | some L => match L.getLast? with
    | none => "empty"
    | some r =>
      let a := r.1.getD 3 0
      let A := (L.take (a-1)).drop 3
      let V := L.dropLast.drop (a-1)
      let ok (n : ℕ) : Bool := let W := A ++ LogicUnity.CrossRepo.RawTransientClosure.copies a V n; stableOK (st++W) && blkE true true 12 W
      let dead := (List.range (L.length+1)).any fun n => 3 < n && Raw.case (L.take n) == .del
      if dead then "a beginning of its first limit tape is under rule 2"
      else if ok 1 && ok 2 && ok 3 then "closing row, iterates 1 to 3 are blocks of the closure"
      else s!"closing row, iterates {ok 1} {ok 2} {ok 3}"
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
    if (k.splitOn "rest").length > 1 then
      let w := why P
      c := c.insert w (c.getD w 0 + 1)
      IO.println s!"{k} | {cs P} | {sh P} | {w}"
    else if k ≠ "in" then IO.println s!"{k} | {cs P} | {sh P}"
  IO.println s!"{n} rows, {L.length} tapes: "
  for x in c.toList do IO.println s!"{x.2}  {x.1}"
