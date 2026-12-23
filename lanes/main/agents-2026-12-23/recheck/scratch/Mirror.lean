import Lake.Build.Trace
open Lake System
/-! `Mirror.lean graph.txt mirror`: is the olean of the mirror the one of the official build? (hash of the file in the mirror against `.olean.hash` of the build) -/
def main (args : List String) : IO UInt32 := do
  let mut same := 0; let mut diff := 0; let mut no := 0; let mut nohash := 0; let mut parts := 0
  for l in (← IO.FS.lines args[0]!) do
    let [m,f,_,_] := (l.splitOn " | ") | continue
    if (f.splitOn "/toolchains/").length > 1 then continue
    for ext in ["olean","olean.server","olean.private"] do
      let g := s!"{(f.dropEnd 5)}{ext}"
      unless ← FilePath.pathExists g do continue
      let c : FilePath := s!"{args[1]!}/{m.replace "." "/"}.{ext}"
      unless ← c.pathExists do
        no := no+1; IO.println s!"NOTINMIRROR {m} {ext}"; continue
      let h ← (do pure (some (← IO.FS.readFile s!"{g}.hash")) : IO (Option String)) <|> pure none
      let some h := h | do nohash := nohash+1; IO.println s!"NOHASH {m} {ext}"; continue
      let x ← computeBinFileHash c
      if x.hex == h.trimAscii.toString then same := same+1; if ext != "olean" then parts := parts+1
      else diff := diff+1; IO.println s!"DIFF {m} {ext}"
  IO.println s!"same {same} (of these {parts} server or private parts), different {diff}, not in mirror {no}, no hash {nohash}"
  return 0
