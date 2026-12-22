import LogicUnity.CrossRepo.DotRankTransientMoveBlock
import LogicUnity.CrossRepo.RoadRankADiagonal

namespace LogicUnity.CrossRepo.DotRankTransientMoveJump

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.DotRankTransientMoveBlock
open LogicUnity.CrossRepo.RoadRankA PointerCover.Stack
open U3

abbrev O := Ordinal.{0}

/-- Append the six-row tail, then anchor the relocated term at its first
row, preserving the unshifted old block and its arbitrary row length. -/
def nctRows (x : U3) (T : ℕ → Pat) (j : ℕ) : Pat :=
  let q := j+(T j).length
  T j ++ (tail j q ++ enc3 x q 0 0 (q+6))

theorem t3_M3 {x : U3} (H : Top x) (S : steps3 x ≠ 0) : t3 (M3 x) = t3 x := by
  apply hasRankRaw_unique _ (raw_theorem_J3 H)
  exact .trans (case_pat3_trans H S) (M_pat3 H S) (raw_theorem_J3 (top_M3 H))

/-- The consumer of the Block equivalence: any rank-advance function
proved for the transient child already holds for the original tail. -/
theorem takes_transient_back {x : U3} (H : Top x) (S : steps3 x ≠ 0)
    {T : ℕ → Pat} {F G : O → O} (J : Jumps T F) (K : Takes (nctRows (M3 x) T) G) :
    Takes (nctRows x T) G := by
  intro U z B E L
  let j := slot U
  let q := j+(T j).length
  let V := U++large.op T j
  have B' : Block V (nextOf (largeOn F) z) := (large_sound.jumps J).step B E L
  have jEq : j = 4+U.length := slot_eq U
  have EqV : V = U++(T j++tail j q) := by
    dsimp [V,q]
    rw [large_op,large_tail]
  have Sz : (stem++V).length+1 = q+6 := by
    have Ss : stem.length = 3 := rfl
    rw [EqV,List.length_append,List.length_append,List.length_append,Ss]
    have Tail : (tail j q).length = 6 := rfl
    rw [Tail]
    dsimp [q]
    omega
  have Eq (y : U3) : U++nctRows y T j = V++suffix V q y := by
    change U++(T j++(tail j q++enc3 y q 0 0 (q+6))) =
      V++enc3 y q 0 0 ((stem++V).length+1)
    rw [Sz,EqV]
    simp only [List.append_assoc]
  have Ch : Block (V++suffix V q (M3 x)) (nextOf G z) := Eq (M3 x) ▸ K B E L
  have Hq : 3 ≤ q := by dsimp [q]; omega
  have Iq : q < (stem++V).length+1 := by rw [Sz]; omega
  exact (Eq x).symm ▸ (block_moved_iff H S B' Hq Iq).mpr Ch

#print axioms t3_M3
#print axioms takes_transient_back
end LogicUnity.CrossRepo.DotRankTransientMoveJump
