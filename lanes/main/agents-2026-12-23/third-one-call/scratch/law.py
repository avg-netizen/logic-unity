s=open('Enum.lean').read()
s=s.replace("def sh (r","""def p3 (X : Array Nat) (i : Nat) : Nat := X.getD i 0
/-- rows at n from the references `X` (index = row number); flag: the row before is an S row -/
def lawAt (X : Array Nat) (n : Nat) (afterS : Bool) : List ((Row × Nat) × Nat × Bool) :=
  let r := List.range n
  let N := (r.filter (3 ≤ ·)).map fun a => ((([0,1,2,a,n,n+1] : Row),3),a,false)
  let K := (r.filter (fun b => 3 ≤ p3 X b)).map fun b => ((([p3 X b,b,n,n+1] : Row),1),b,false)
  let F := (r.filter (fun z => 3 ≤ p3 X (p3 X z))).map fun z => ((([p3 X (p3 X z),p3 X z,z,n,n+1] : Row),2),z,false)
  let S := (r.filter (fun t => 3 ≤ p3 X (p3 X t))).flatMap fun t => (r.filter (t < ·)).map fun z =>
    ((([p3 X (p3 X t),p3 X t,t,z,n,n+1] : Row),3),z,true)
  let V := if afterS && 3 ≤ p3 X (p3 X (p3 X (n-2))) then
    [((([p3 X (p3 X (p3 X (n-2))),p3 X (p3 X (n-2)),p3 X (n-2),n-2,n-1,n,n+1] : Row),3),n-1,false)] else []
  N ++ K ++ F ++ S ++ V
def sh (r""")
i=s.index("partial def go")
s=s[:i]+"""partial def go (N : Nat) (U : Pat) (X : Array Nat) (fl : Bool) (cnt : IO.Ref Nat) : IO Unit := do
  let n := U.length + 3
  if n > 3 then
    cnt.modify (·+1)
    match Tool.reader.run U with
    | some (.low f) => IO.println s!"{n} wN {wN eC f.1} | {String.intercalate " " (U.map sh)}"
    | some (.idx _) => IO.println s!"{n} IDX | {String.intercalate " " (U.map sh)}"
    | none => pure ()
  if n < N then
    for (r,q,b) in lawAt X (n+1) fl do go N (U++[r]) (X.push q) b cnt
def main (a : List String) : IO Unit := do
  let c ← IO.mkRef 0
  go (a[0]!.toNat!) [] #[0,0,1,2] false c
  IO.println s!"count {← c.get}"
"""
open('Law.lean','w').write(s)
