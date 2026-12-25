import LogicUnity.CrossRepo.RoadRankLinkFrameGrow

/-! The actual second-floor tape, not a surrogate fragment.
The finite deterministic opening only identifies a single infinite
family whose rankability is equivalent to D2. -/
namespace LogicUnity.CrossRepo.DotRankMovingHeaderD2

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

def D2 : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),
   ([2,3,4,5],1),([2,3,4,5,6],2),([4,5,6,7],1),([4,5,6,7,8],2)]

def prefix19 : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),
   ([2,3,4,5],1),([2,3,4,5,6],2),([4,5,6,7],1),
   ([2,3,4,6,7,8],3),([2,3,4,5,6,7,8,9],4),
   ([0,1,2,8,9,10],3),([0,1,2,3,8,9,10,11],4),
   ([0,1,2,3,4,8,9,10,11,12],5),
   ([0,1,2,3,4,5,8,9,10,11,12,13],6),
   ([0,1,2,3,4,5,6,8,9,10,11,12,13,14],7),
   ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],8),
   ([8,9,10,14,15,16],3),([8,9,10,11,14,15,16,17],4),
   ([8,9,10,11,12,14,15,16,17,18],5),
   ([8,9,10,11,12,13,14,15,16,17,18,19],6),
   ([14,15,16,18,19,20],3)]

def stripe : Pat := [([14,15,16,17,18,19,20,21],4)]

def frontier : Pat := prefix19++(stripe++[([0,1,2,20,21,22],3)])

def iterateM : ℕ→Pat→Option Pat
  | 0,P=>some P
  | k+1,P=>if Raw.case P=.M then (M P).bind (iterateM k) else none

theorem iterateM_rank {P Q:Pat} {k:ℕ} (e:iterateM k P=some Q) :
    Ranked P ↔ Ranked Q := by
  induction k generalizing P with
  | zero =>
    simp only [iterateM,Option.some.injEq] at e
    subst Q;rfl
  | succ k ih =>
    unfold iterateM at e
    split at e
    next c =>
      cases em:M P with
      | none=>simp [em] at e
      | some R=>
        simp only [em,Option.bind_some] at e
        exact (LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.transRank c em).trans (ih e)
    next c=>contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem D2_opening : iterateM 18 D2=some frontier := by decide

theorem D2_rank_iff_frontier : Ranked D2 ↔ Ranked frontier :=
  iterateM_rank D2_opening

theorem frontier_valid : Valid frontier := valid_iff_syntax.mpr (by decide)

theorem frontier_branch : Branch frontier
    (fun m=>prefix19++copies 20 stripe (2^(m+1))) :=
  read (U:=prefix19) (D:=stripe) (b:=20) (i:=21) (by decide) (by decide) frontier_valid

/-- The exact remaining task is all repetitions of the width-eight
face at the real (14,15,16) site, not the first eighteen calls. -/
theorem D2_rank_iff_stripes : Ranked D2 ↔
    ∀ m,Ranked (prefix19++copies 20 stripe (2^(m+1))) :=
  D2_rank_iff_frontier.trans frontier_branch.iff_rank

#print axioms D2_opening
#print axioms D2_rank_iff_stripes
end LogicUnity.CrossRepo.DotRankMovingHeaderD2
