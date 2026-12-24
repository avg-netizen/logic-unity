import LogicUnity.CrossRepo.RoadCrossRootBackBlocksCls
/-! The functions are those of `outside-four/scratch/Sort8.lean` (C); the main program is new: calls from wide limit tapes. A program, not proved. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawStableFrontier LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def leafU (U : T) : Bool := Wide.leafBF U || wideKB U
def stub' (j : ℕ) : List ℕ × ℕ := ([3,4,j,j+1],1)
/-- Rule 5 at the last row of W does not reach across the end of A: with r the last row, of step s, not `r[s+1 from the end] < slot A ≤ r[s from the end]`. -/
def far (A W : T) : Bool :=
  let r := W.getLast?.getD ([],0)
  let e (k : ℕ) : ℕ := r.1.reverse.getD k 0
  !(decide (e (r.2+1) < slot A ∧ slot A ≤ e r.2))
abbrev Me := StateM (Std.HashMap (Bool × T × T) Bool)
/- The answers are kept in a table; blocks with more than 40 rows are not read. -/
mutual
partial def word (five : Bool) (fuel : ℕ) (A V : T) : Me Bool := do
  if V.isEmpty then return true
  match (← get).get? (true,A,V) with
  | some b => return b
  | none =>
    let b ← word' five fuel A V
    modify fun s => s.insert (true,A,V) b
    return b
partial def blkE (five : Bool) (fuel : ℕ) (U : T) : Me Bool := do
  if U.isEmpty then return true
  if 40 < U.length then return false
  match (← get).get? (false,[],U) with
  | some b => return b
  | none =>
    let b ← blkE' five fuel U
    modify fun s => s.insert (false,[],U) b
    return b
partial def word' (five : Bool) (fuel : ℕ) (A V : T) : Me Bool := do
  for i in List.range V.length do
    let W := V.take (i+1)
    let R := V.drop (i+1)
    let d := A.length
    let B := unlayer 0 d W
    let C := unlayer 1 d W
    let mut ok := decide (W = [stub' (d+4)])
    if !ok && decide (A++W = product A B) then ok ← blkE five fuel B
    if !ok && decide (A++W = layer 1 A C) then ok ← blkE five fuel C
    if !ok && decide (1 < W.length ∧ A++W = closeAt A W.dropLast) then ok ← word five fuel A W.dropLast
    if !ok && decide (2 < W.length) then
      let X := W.dropLast.dropLast
      if A++W = closeAt (A++X) [nodeRow (slot A) (slot (A++X))] then ok ← word five fuel A X
    if !ok && five && decide (0 < fuel ∧ (A++W).length < 40 ∧ Raw.case (st++A++W) = .M) && stableOK (st++A++W) then
      match childOf (st++A++W) with
      | some Q => if Q.take (st++A).length = st++A ∧ (st++A).length < Q.length ∧ (Q.drop 3).all formOK ∧ far A W then
          ok ← word five (fuel-1) A (Q.drop (st++A).length)
      | none => pure ()
    if ok then if ← word five fuel (A++W) R then return true
  return false
partial def blkE' (five : Bool) (fuel : ℕ) (U : T) : Me Bool := do
  if leafU U then return true
  for i in List.range U.length do
    if 0 < i then if ← blkE five fuel (U.take i) then if ← word five fuel (U.take i) (U.drop i) then return true
  if 0 < fuel ∧ U.length < 40 then
    if stableOK (st++U) then
      match childOf (st++U) with
      | some Q => if Q.take 3 = st ∧ (Q.drop 3).all formOK ∧ Raw.case (st++U) = .M then return ← blkE five (fuel-1) (Q.drop 3)
      | none => pure ()
  return false
end
partial def tapeE (five : Bool) (n : ℕ) (P : T) : Me Bool := do
  if P.length < 3 then return true
  if decide (P.take 3 = st ∧ (P.drop 3).all formOK) && stableOK P then if ← blkE five 12 (P.drop 3) then return true
  if n = 0 ∨ P.length > 40 then return false
  match childOf P with
    | some Q => tapeE five (n-1) Q
    | none => return false
def lim : ℕ → T → Option T
  | 0, _ => none
  | n+1, P => match childOf P with | some Q => if Q.length > 60 then none else lim n Q | none => some P

def ext (P : T) : List T := ((rowsAt (P.length+1)).filter fun r => formOK r).map fun r => P ++ [r]
def sh (P : T) : String := " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def cs (P : T) : String := match Raw.case P with | .zero => "0" | .del => "2" | .successor => "3" | .M => "5" | .limit => "4"
/-- The first limit tape is closeAt A V: is there a row in V, not a closing row, for which rule 5 reaches across the end of A? -/
def why (P : T) : String := match lim 200 P with
  | none => "no limit tape within the budget"
  | some L => if (List.range (L.length+1)).any fun n => 3 < n && Raw.case (L.take n) == .del then "dead beginning" else
      let a := (L.getLast?.getD ([],0)).1.getD 3 0
      let A := (L.take (a-1)).drop 3
      let V := L.dropLast.drop (a-1)
      let bad (n : ℕ) : Bool := Raw.case (L.take (a-1+n+1)) == .M && !(V.take (n+1) |>.getLast? |>.map (· == stub' (a+n)) |>.getD false) && !(far A (V.take (n+1)))
      if (List.range V.length).any bad then "closing row, a row of V reaches across" else s!"closing row, other: {sh L}"

open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide in
def tests : List (String × Bl) :=
  let om : Bl := .leaf [nodeRow 3 4]
  let C : Bl := seedB
  let R := Bl.row C
  [("ov eps C",R (.ov (.st .eps) C)),("ov eps C after w",.row om (.ov (.st .eps) C)),("eps after ow",.row (.pow om om) (.ov (.st .eps) C)),("ov cp eps C",R (.ov (.cp (.st .eps)) C)),("ov eps (w^C)",R (.ov (.st .eps) (.pow om C))),("ov eps (w*w)",R (.ov (.st .eps) (.mul om om))),("ov eps (w^w)",R (.ov (.st .eps) (.pow om om))),("ins0 C C",R (.st (.ins 0 C C)))]
def _root_.main (_ : List String) : IO Unit := do
  let mut s1 : Std.HashMap (Bool × T × T) Bool := {}
  let mut s2 : Std.HashMap (Bool × T × T) Bool := {}
  let o ← IO.getStdout
  for (n,B) in tests do
    let P := st ++ B.rows
    IO.println s!"{n}: {P.length} rows, rule {cs P}, read as wide {(LogicUnity.CrossRepo.RoadCrossRoot.Comp.rdP B.rows).isSome} | {if P.length < 30 then sh P else ""}"
    o.flush
    if Raw.case P == .limit then
      for m in [0] do
        match LogicUnity.CrossRepo.RawCallOrder.rawStep P m with
        | some Q =>
          if Q.length ≤ 40 then
            let (b,t) := (tapeE false 40 Q).run s1
            s1 := t
            let (b2,t2) := if b then (true,s2) else (tapeE true 40 Q).run s2
            s2 := t2
            IO.println s!"   call {m}: {Q.length} rows, programs find it: {b} {b2}, wide {(LogicUnity.CrossRepo.RoadCrossRoot.Comp.rdP (Q.drop 3)).isSome}, rule {cs Q} | {sh Q}"
          else IO.println s!"   call {m}: {Q.length} rows, not read"
          o.flush
        | none => IO.println "   no call"
