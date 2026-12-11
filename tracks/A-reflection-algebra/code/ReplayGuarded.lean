import LogicUnity.Lanes.AstraA6.RawReplayGuarded
import LogicUnity.Lanes.AstraA6.InitChildStemTrace

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA6

def feedHash (h : UInt32) (x : ℕ) : UInt32 := (h ^^^ x.toUInt32) * 16777619

def patternHash (P : RawArray) (t : Row × ℕ) : UInt32 :=
  let row (h : UInt32) (r : Row × ℕ) :=
    r.1.foldl feedHash (feedHash (feedHash h r.1.length) r.2)
  row (P.foldl row 2166136261) t

def main (args : List String) : IO Unit := do
  let m := (args.getD 0 "1").toNat?.getD 1
  let fuel := (args.getD 1 "962319").toNat?.getD 962319
  let whole := (firstInitPrefix++initChildRows m).toArray
  let P := whole.pop
  let t := whole.getD (whole.size-1) ([],0)
  if !replayCheckNew P 0 then throw (IO.userError "seed failed local check")
  match replayArrayMoves fuel (P,t) with
  | none=>throw (IO.userError "replay stopped or failed a guard")
  | some (Q,s)=>
    IO.println s!"child={m} moves={fuel} rows={Q.size+1} case={repr (replayClassArray Q s)}"
    IO.println s!"checksum decimal={patternHash Q s}"
    if s.1.length≤16 then IO.println s!"terminal={s}"
