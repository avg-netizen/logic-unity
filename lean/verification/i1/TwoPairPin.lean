import LogicUnity.Lanes.AstraA7.OrbitTwo
import LogicUnity.Lanes.AstraA9.TapeRank

/-! Statement pin for the rank of the two-pair start tape (integrator's
check, 2026-12-13). Written outside the lanes' namespaces: the literal
five rows, the unfolded statement, and the axioms of two derivations. -/

open LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- The base, a root at 3, and two pairs over it. -/
def tapeTwo : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([2,3,5,6],1)]

theorem start_two_literal : LogicUnity.Lanes.AstraA7.Stages.startTape 2=tapeTwo := by decide

/-- From the completion lane's proof. -/
theorem tapeTwo_has_rank : ∃ α,HasRankRaw tapeTwo α :=
  start_two_literal ▸
    LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.two_ranked

/-- From the floor lane's proof. -/
theorem tapeTwo_has_rank' : ∃ α,HasRankRaw tapeTwo α :=
  start_two_literal ▸ LogicUnity.Lanes.AstraA9.Tape.two_ranked

#print axioms tapeTwo_has_rank
#print axioms tapeTwo_has_rank'
