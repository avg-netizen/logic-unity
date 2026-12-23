import LogicUnity.CrossRepo.RawCallOrder
import LogicUnity.CrossRepo.OmegaLinedSeeds
/-! What the library says on the tapes of a file: validity (`patternSyntax`, equivalent to `Valid` by `valid_iff_syntax`), the rule (`Raw.case`), the calls (`rawStep`). -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
def readTape (s : String) : Pat := (s.splitOn ";").map fun r => match r.splitOn "/" with
  | [t,l] => (((t.splitOn ",").filter (· ≠ "")).map String.toNat!,l.toNat!)
  | _ => ([],0)
def showT : Option Pat → String
  | none => "-"
  | some P => ";".intercalate (P.map fun r => ",".intercalate (r.1.map toString)++"/"++toString r.2)
def num (P : Pat) : ℕ := match Raw.case P with | .zero => 1 | .del => 2 | .successor => 3 | .limit => 4 | .M => 5
def answer (P : Pat) : String := if OmegaLinedSeeds.patternSyntax P = true then
    let k := num P
    "|".intercalate (["1",toString k] ++ (List.range (if k = 4 ∧ P.length ≤ 60 then 3 else 2)).map fun i => showT (RawCallOrder.rawStep P i))
  else "0"
def main (a : List String) : IO Unit := do
  let d := a.head!
  let h ← IO.FS.Handle.mk (d++"/in.txt") .read
  let g ← IO.FS.Handle.mk (d++"/lib.txt") .write
  let mut n := 0
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    g.putStrLn (answer (readTape l.trimAsciiEnd.toString))
    n := n+1
  IO.println s!"{n} tapes"
