import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootOpsCount
/-! All valid tapes P with p rows that are not under rule 4 and whose call is in the recursive class: how long is the call? Computation, no proof. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open BOPath.Above BOPath.Above.Product
def sh (r : Row × Nat) : String := toString r.1 ++ "/" ++ toString r.2
def look (P : Pat) (tab : IO.Ref (Array Nat)) (ex : IO.Ref (Array String)) : IO Unit := do
  match Raw.case P with
  | .M | .del | .successor =>
    let q := match Raw.case P with | .M => M P | _ => some P.dropLast
    if let some Q := q then
      if Q.length ≥ 6 && Q == stem ++ Q.drop 3 then
        if (Tool.reader.run (Q.drop 3)).isSome then
          tab.modify fun a => a.set! Q.length (a[Q.length]!+1)
          if (← ex.get)[Q.length]! == "" then
            ex.modify fun a => a.set! Q.length s!"{String.intercalate " " (P.map sh)}  =>  {String.intercalate " " ((Q.drop 3).map sh)}"
  | _ => pure ()
partial def go (N : Nat) (P : Pat) (c : IO.Ref Nat) (tab : IO.Ref (Array Nat)) (ex : IO.Ref (Array String)) : IO Unit := do
  if P.length == N then
    c.modify (·+1); look P tab ex
  else for r in Count.rowsAt (P.length+1) do go N (P++[r]) c tab ex
def main (a : List String) : IO Unit := do
  for N in [4:(a[0]!.toNat!)+1] do
    let c ← IO.mkRef 0
    let t ← IO.mkRef (Array.replicate 60 0)
    let e ← IO.mkRef (Array.replicate 60 "")
    go N [([0,1,2],1),([0,1,2,3],1)] c t e
    IO.println s!"p = {N}: {← c.get} valid tapes; bound 3p-7 = {3*N-7}"
    for i in [0:60] do
      if (← t.get)[i]! > 0 then IO.println s!"  call with {i} rows: {(← t.get)[i]!}   {(← e.get)[i]!}"
    (← IO.getStdout).flush
