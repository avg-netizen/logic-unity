import DefFlat
open LogicUnity.CrossRepo.PatMat
def re {N : ℕ} (A : Mx N) : Mx N := let t := (A.map List.ofFn).toArray; (List.range t.size).map fun p => let c := (t.getD p []).toArray; fun m => c.getD m 0
def line {N : ℕ} (A : Mx N) : String := ";".intercalate (A.map fun c => ",".intercalate ((List.ofFn c).map toString))
def rels {N : ℕ} (A : Mx N) : String := String.join ((List.range N).flatMap fun m => (List.range A.length).flatMap fun i => (List.range A.length).map fun j => if i = j ∨ Anc (ent A) (m+1) i j then "1" else "0")
partial def go {N : ℕ} (d len : ℕ) (A : Mx N) : IO Unit := do
  if A.length ≤ len ∧ A ≠ [] then
    IO.println s!"T {N} {line A} {rels A}"
    for n in [0,1,2] do
      let B := re (expand A n)
      IO.println s!"X {N} {line A} {n} {line B}"
      if d > 0 ∧ (n < 2 ∨ d > 2) then go (d-1) len B
#eval go 6 9 (re (chain 2 3))
#eval go 5 9 (re (chain 3 2))
#eval go 5 8 (re (chain 3 3))
#eval go 4 8 (re (chain 4 3))
#eval go 4 9 (re (chain 1 3))
