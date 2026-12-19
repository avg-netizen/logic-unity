import Proofs.III25.FunctionalPrefix
import Lean

/-!
# A kernel-checked comparison in A₉

The elaborator prepares a candidate table with a binary lookup tree.
The only facts about it used below follow by kernel reduction and
the soundness of the row prefix checker.
-/

namespace LogicUnity.CrossRepo.RealizeTableNine

open Proofs.III25

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let size := 512
  let mut t : Array (Array Nat) := Array.replicate size #[]
  for i in [1:size] do
    let x := size-i
    let mut y := x+1
    let mut r := #[y]
    for _ in [1:size] do
      if y == size then break
      let p := t[y]!
      y := p[x % p.size]!
      r := r.push y
    t := t.set! x r
  let table := t
  let arg := mkIdent `a
  let rec branch (lo : Nat) : Nat → CommandElabM Term
    | 0 => do
      let vals : Array Term := table[lo]!.map fun x => quote x
      `(some #[$[$vals],*])
    | d+1 => do
      let mid := lo + 2^d
      let l ← branch lo d
      let r ← branch mid d
      `(if $arg < $(quote mid) then $l else $r)
  let expr ← branch 0 9
  elabCommand (← `(private def $(mkIdent `candidate) ($arg : ℕ) : Option (Array ℕ) := $expr))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
private theorem verified : fPrefixesCheck 512 candidate = true := by decide +kernel

private theorem cell {a b v : ℕ} (ha : 0 < a) (hA : a < 512) (hb : 0 < b)
    (hB : b ≤ 512) (r : fReadTable 512 candidate a b = some v) :
    value 512 a b = v := by
  apply fReadTable_sound_given_rows (value_source 512) ha hA.le hb hB _ r
  intro xs e
  exact fPrefix_sound (value_source 512) verified ha hA e

theorem generator : value 512 1 1 = 2 ∧ value 512 1 2 = 12 ∧
    value 512 1 4 = 240 ∧ value 512 1 16 = 512 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply cell <;> decide +kernel

theorem fifteen : value 512 15 1 = 16 ∧ value 512 15 16 = 256 := by
  constructor <;> apply cell <;> decide +kernel

theorem intermediate : value 512 3 2 = 8 ∧ value 512 1 8 = 256 ∧
    value 512 2 8 = 448 := by
  refine ⟨?_,?_,?_⟩ <;> apply cell <;> decide +kernel

theorem next_intermediate : value 512 3 8 = 480 ∧ value 512 12 8 = 480 := by
  constructor <;> apply cell <;> decide +kernel

end LogicUnity.CrossRepo.RealizeTableNine

#print axioms LogicUnity.CrossRepo.RealizeTableNine.generator
#print axioms LogicUnity.CrossRepo.RealizeTableNine.fifteen
#print axioms LogicUnity.CrossRepo.RealizeTableNine.intermediate
#print axioms LogicUnity.CrossRepo.RealizeTableNine.next_intermediate
