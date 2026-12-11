import LogicUnity.Lanes.AstraA2.NamedBound

/-!
# The uncut BO patterns up to their first limit (Opus lane A6)

`paired n` (`AstraA2.NamedBound`) is the uncut prefix of Qi's p_BO with `n` complete pairs.
We describe its first limit `L n` recursively: `L (n+1)` is `paired n`, two root rows at
`c = 2n+5`, and a *relative* relocation of `L n` (its first row dropped) rooted at the
triple `(c, c+1, c+2)`: every entry `x ≥ 3` becomes `x + c`, entries `0,1,2` become
`c, c+1, c+2` — except in the final (limit) row, whose `0,1,2` stay.

Kernel `decide` proves `moves (3n+4) (paired n) = some (L n)` and `case (L n) = .limit`
for n = 1,…,4, and the shape of the last two rows (the first-limit formula of the A3 lane).
-/

namespace LogicUnity.Lanes.OpusA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

/-- Relative relocation of one row by `c`; `keep` keeps the root entries `0,1,2`. -/
def relRow (c : ℕ) (keep : Bool) (r : Row × ℕ) : Row × ℕ :=
  (r.1.map (fun x => if x < 3 then (if keep then x else x + c) else x + c), r.2)

/-- Relative relocation of a pattern (its first row dropped); the last row keeps `0,1,2`. -/
def rel (c : ℕ) (p : Pat) : Pat :=
  ((p.drop 1).dropLast.map (relRow c false)) ++ ((p.drop 1).getLast?.map (relRow c true)).toList

/-- The first limit of the first complete pair (`first_pair_moves` target). -/
def L1 : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],2),
  ([0,1,2,5,6],2),([0,1,2,5,6,7],3),([5,6,7,8],1),([5,6,7,8,9],2),([5,6,7,8,9,10],3),
  ([0,1,2,9,10,11],3)]

/-- `paired n` followed by the two root rows at `c = 2n+5`. -/
def head (n : ℕ) : Pat := paired n ++ [nodeRow 0 (2*n+5), nodeRow (2*n+5) (2*n+6)]

/-- The recursive description of the first limit of `paired n`. -/
def L : ℕ → Pat
  | 0 => []
  | 1 => L1
  | n+2 => head (n+1) ++ rel (2*n+7) (L (n+1))

/-- The last two rows predicted by the A3 lane's first-limit formula, `a = n(n+4)`. -/
def lastTwo (n : ℕ) : Pat :=
  [(List.range' (n*(n+4)) 6, 3), ([0,1,2,n*(n+4)+4,n*(n+4)+5,n*(n+4)+6], 3)]

theorem L1_eq_childBlock : L 1 = AstraA.Named.prefix4 ++ childBlock 5 := by decide

theorem first_limit_1 : moves 7 (paired 1) = some (L 1) := by decide
set_option maxRecDepth 100000 in
theorem first_limit_2 : moves 10 (paired 2) = some (L 2) := by decide
set_option maxRecDepth 100000 in
theorem first_limit_3 : moves 13 (paired 3) = some (L 3) := by decide
set_option maxRecDepth 100000 in
theorem first_limit_4 : moves 16 (paired 4) = some (L 4) := by decide

set_option maxRecDepth 100000 in
theorem L_shape : ∀ n ∈ [1,2,3,4], Raw.case (L n) = .limit ∧ (L n).length = n*(n+4)+5 ∧
    (L n).drop (n*(n+4)+3) = lastTwo n := by decide

set_option maxRecDepth 100000 in
/-- The descent correspondence at its first nodes: the E-children of `L 2` (after two M
moves) are `head 1 ++ rel 7` of the E-children of `L 1` (after one M move), m = 1,2,3. -/
theorem E_children_rel : ∀ m ∈ [0,1,2],
    ((E (L 1) (m+1)).bind (moves 1)).map (fun q => head 1 ++ rel 7 q) =
      (E (L 2) (m+1)).bind (moves 2) ∧
    ((E (L 1) (m+1)).bind (moves 1)).map Raw.case = some .limit := by decide

end LogicUnity.Lanes.OpusA6

#print axioms LogicUnity.Lanes.OpusA6.L1_eq_childBlock
#print axioms LogicUnity.Lanes.OpusA6.first_limit_4
#print axioms LogicUnity.Lanes.OpusA6.L_shape
#print axioms LogicUnity.Lanes.OpusA6.first_limit_1
#print axioms LogicUnity.Lanes.OpusA6.first_limit_2
#print axioms LogicUnity.Lanes.OpusA6.first_limit_3
#print axioms LogicUnity.Lanes.OpusA6.E_children_rel

