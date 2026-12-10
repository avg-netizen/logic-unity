import LogicUnity.Lanes.OpusA6.Shifted

/-!
# The relative Q′ block: where `rank_childBlock` stops transporting (Opus lane A7)

A *shifted* Q′ block replaces the root entries `0,1,2` of `childBlock a` by `c,c+1,c+2`
(all rows but the final limit row, which keeps `0,1,2`, as in `OpusA6.rel`).

* `L2_split` : the first limit `L 2` of `paired 2` *is* such a block: an 11-row prefix
  `P7` followed by `shiftedBlock 7 12`.  So "relative `rank_childBlock`" for `c = 7`
  is literally the statement `rank (L 2) = rank P7 + Ξ`.
* `case_shifted` : Qi's type test (Def. 2.15–2.16) hard-codes the prefix `0,1,2`;
  a pattern whose last row does not start with `0,1,2` is never `successor` or `limit`.
* `shifted_leaf_case` : hence the leaf step of `AstraA3.rank_append` — append
  `nodeRow 0 j`, which `case_node` makes a successor — has no shifted analogue: the
  shifted leaf `(c,c+1,c+2,j,j+1)/2` (`c ≠ 0`) is transient (or deleted).
  This is the exact point where `rank_append`/`rank_childBlock` fail to relativise.
* `Y1_eq` : the first E-child of the shifted leaf limit `X5lim`, run to its next
  non-M case (10 M moves), with roots `(7,8,x,x+1)/1` in place of `nodeRow 0 x`.
-/

namespace LogicUnity.Lanes.OpusA7
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

/-- Replace the root entries `0,1,2` of a row by `c,c+1,c+2`. -/
def shiftRoot (c : ℕ) (r : Row × ℕ) : Row × ℕ :=
  (r.1.map (fun x => if x < 3 then x + c else x), r.2)

/-- The shifted Q′ block: `childBlock a` with roots `c,c+1,c+2`, final limit row kept. -/
def shiftedBlock (c a : ℕ) : Pat :=
  (childBlock a).dropLast.map (shiftRoot c) ++ [nodeRow (a+4) (a+5)]

/-- The 11-row prefix of `L 2` below the shifted block. -/
def P7 : Pat := (L 2).take 11

theorem L2_split : L 2 = P7 ++ shiftedBlock 7 12 := by decide

theorem unshifted_split : L 1 = AstraA.Named.prefix4 ++ childBlock 5 := L1_eq_childBlock

/-- Qi's type test only recognises rows beginning `0,1,2`. -/
theorem case_shifted {q : Pat} {s : Row} {l : ℕ} (hq : q.length ≠ 1) (hs : s.take 3 ≠ [0,1,2]) :
    Raw.case (q ++ [(s,l)]) ≠ .successor ∧ Raw.case (q ++ [(s,l)]) ≠ .limit := by
  have hk : kind (q ++ [(s,l)]) = .M := by rw [kind_concat hq]; simp [hs]
  unfold Raw.case
  split_ifs <;> simp [hk]

/-- The shifted leaf row. -/
theorem shiftRoot_leaf (c j : ℕ) (hj : 3 ≤ j) :
    shiftRoot c (nodeRow 0 j) = ([c,c+1,c+2,j,j+1],2) := by
  simp [shiftRoot, nodeRow]; omega

/-- **The obstruction.** The leaf step of `rank_append` (`case_node`: appending
`nodeRow 0 j` gives a successor) fails for every shifted root `c ≠ 0`. -/
theorem shifted_leaf_case (X : Pat) {c j : ℕ} (hc : c ≠ 0) (hj : 3 ≤ j) :
    Raw.case (base ++ X ++ [shiftRoot c (nodeRow 0 j)]) ≠ .successor ∧
    Raw.case (base ++ X ++ [shiftRoot c (nodeRow 0 j)]) ≠ .limit := by
  rw [shiftRoot_leaf c j hj]
  apply case_shifted (by simp [base])
  simp; omega

/-- Contrast: unshifted, the same row is a successor (`case_node`). -/
theorem unshifted_leaf_case (X : Pat) (j : ℕ) :
    Raw.case (base ++ X ++ [nodeRow 0 j]) = .successor := by
  rw [case_node]; rfl

def Y1 : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],2),
  ([0,1,2,5,6],2),([2,5,6,7],1),([0,1,2,7,8],2),([0,1,2,7,8,9],3),([7,8,9,10],1),
  ([7,8,9,10,11],2),([7,8,9,10,11,12],2),([7,8,12,13],1),([7,8,12,13,14],2),
  ([7,8,12,13,14,15],3),([0,1,2,14,15,16],3),([14,15,16,17],1),([14,15,16,17,18],2),
  ([14,15,16,17,18,19],3),([0,1,2,18,19,20],3)]

/-- First E-child of `X5lim`, after 10 M moves: a limit whose roots are the pointer pair
`(7,8)` (`(7,8,12,13)/1` where the unshifted block has `nodeRow 0 12`). -/
theorem Y1_eq : (E X5lim 1).bind (moves 10) = some Y1 ∧ Raw.case Y1 = .limit := by decide

/-- Consequently every rank of `paired 2` bounds a rank of `Y1`. -/
theorem Y1_below : Below Y1 (paired 2) := by
  obtain ⟨z, hz, hm⟩ := Option.bind_eq_some_iff.mp Y1_eq.1
  exact Below.comp (Below.comp (below_moves hm)
    (below_E 0 X5_not_successor.2.2.2 hz)) (Below.comp (below_moves X5_not_successor.2.2.1) X5_below)

end LogicUnity.Lanes.OpusA7

#print axioms LogicUnity.Lanes.OpusA7.L2_split
#print axioms LogicUnity.Lanes.OpusA7.case_shifted
#print axioms LogicUnity.Lanes.OpusA7.shifted_leaf_case
#print axioms LogicUnity.Lanes.OpusA7.unshifted_leaf_case
#print axioms LogicUnity.Lanes.OpusA7.Y1_eq
#print axioms LogicUnity.Lanes.OpusA7.Y1_below
