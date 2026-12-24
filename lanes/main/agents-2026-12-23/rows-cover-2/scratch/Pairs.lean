import RoadMixedRowsProg
import Test
open LogicUnity.CrossRepo.MixedRows LogicUnity.TrackA LogicUnity.TrackA.Raw
-- all pairs (i,j), i ≠ j, of the tapes of a file: how many are covered, and how many of them against the order of the file; the numbers of the values are the first entries of the second file
instance : Inhabited Frt := ⟨.nil⟩
def mainP (as : List String) : IO Unit := do
  let ts ← IO.FS.lines (as[0]!)
  let ks := (← IO.FS.lines (as[1]!)).map fun l => ((l.splitOn " ")[0]!).toNat!
  let fs := ts.map fun t => let X := read (pTape t); toF X.length 0 X
  let mut yes := 0
  let mut bad := 0
  let mut h : UInt64 := 7
  for i in [0:fs.size] do
    for j in [0:fs.size] do
      if i ≠ j then
        if decide (rem true fs[i]! fs[j]! = .nil) then
          yes := yes + 1
          h := h * 1000003 + UInt64.ofNat (i * 100000 + j)
          if ks[i]! > ks[j]! then bad := bad + 1
  IO.println s!"tapes {fs.size}; rows cover: {yes}, against the order {bad}; hash {h}"
