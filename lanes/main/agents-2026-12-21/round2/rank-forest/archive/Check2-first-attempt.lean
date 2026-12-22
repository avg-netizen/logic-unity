import LogicUnity.CrossRepo.RoadRankCSix
import LogicUnity.TrackA.TowerE
/-! Evidence for the residual (not a proof).  Target: does the pattern `p_ep`, moved under
the first tail row, expand to forest tapes the way `p_ep` expands to forest patterns?
Halting condition: one run; `E m` for m = 1, 2 only; at most 40 transient steps each. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open BOPath BOPath.Above.Product PointerCover.Stack RoadRankA RoadRankC

def tape (x : F) : Pat :=
  stem ++ (factorRows ++ (epsStep (slot factorRows) ++
    (RoadRankA.tail (slot factorRows) (slot factorRows+2) ++
      enc x (slot factorRows+2) (slot factorRows+2+6))))

/-- Apply the transient step while the case is `M`; returns the number of steps too. -/
def settle : ℕ → ℕ → Pat → ℕ × Pat
  | 0, k, p => (k, p)
  | fuel+1, k, p =>
    if Raw.case p = .M then
      match Raw.M p with
      | some q => settle fuel (k+1) q
      | none => (k, p)
    else (k, p)

/-- Qi's `p_ep` (rank `ε₀`, `raw_rank_pEp`). -/
def pEpAbs : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),
  ([3,4,5,6],1),([0,1,2,5,6,7],3)]

/-- The same four last rows under the first tail row 11: root 17, child 18, unit row over
the pair (17,18), limit row with parent the unit row. -/
def pEpRel : Pat := tape (path 2) ++ [([17,18,19,20],1),([0,1,2,19,20,21],3)]

#eval pEpRel.drop 16
#eval (Raw.case pEpAbs, Raw.case pEpRel)
#eval (Raw.E pEpAbs 1).map fun q => q.drop 4
#eval (Raw.E pEpRel 1).map fun q => q.drop 18
-- absolute: E m, then transient steps, is the forest pattern of PhiW (2^m - 1)
#eval [1,2].map fun m => (Raw.E pEpAbs m).map fun q =>
  ((settle 40 0 q).1, decide ((settle 40 0 q).2 = pat (PhiW (2^m-1))))
-- under the tail: E m, then transient steps, is the forest tape of PhiW (2^m - 1)
#eval [1,2].map fun m => (Raw.E pEpRel m).map fun q =>
  ((settle 40 0 q).1, decide ((settle 40 0 q).2 = tape (PhiW (2^m-1))))

/-! Second question of the same run: the settled patterns are not literally `PhiW` (the
trees come out in another listing).  Compare the two settled patterns with each other: move
the absolute rows (root `(0,1,2,j,j+1)/2` to a limit row with parent 11, every index up by
14) and test equality with the rows found under the tail. -/
def reloc (r : Row × ℕ) : Row × ℕ :=
  match r with
  | ([0,1,2,j,_],2) => ([0,1,2,11,j+14,j+15],3)
  | ([0,1,2,p,j,_],3) => ([0,1,2,p+14,j+14,j+15],3)
  | r => r

#eval (Raw.E pEpAbs 1).map fun q => ((settle 40 0 q).2.drop 2, Raw.case (settle 40 0 q).2)
#eval (Raw.E pEpRel 1).map fun q => ((settle 40 0 q).2.drop 16, Raw.case (settle 40 0 q).2)
#eval [1,2].map fun m =>
  match Raw.E pEpAbs m, Raw.E pEpRel m with
  | some a, some b =>
    decide (((settle 40 0 a).2.drop 2).map reloc = (settle 40 0 b).2.drop 16) &&
      decide ((settle 40 0 b).2.take 16 = (tape .nil))
  | _, _ => false
