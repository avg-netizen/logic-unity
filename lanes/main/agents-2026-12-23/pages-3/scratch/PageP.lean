import LogicUnity.CrossRepo.PointerCoverMixed
import LogicUnity.CrossRepo.RealizeRowSolver
import LogicUnity.CrossRepo.RoadCrossRootMainStage0
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwrAction
import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainValue
/-! The names added to the Mixed page and the Track A page by `pages-3`. -/
open LogicUnity.CrossRepo Alexander313.Carlson
section Mixed
open PointerCover.Stack
#check @amount_atom
#check @amount_copy
#print axioms amount_atom
#print axioms amount_copy
#check @RealizeRowSolver.solve_iff
#check @RealizeRowSolver.witness_iff
#print axioms RealizeRowSolver.solve_iff
#print axioms RealizeRowSolver.witness_iff
end Mixed
section TrackA
#check @R1_iff
#check @R2_iff
#print axioms R1_iff
#print axioms R2_iff
#check @Str.IsPattern
#check @MainTrack.Chain.Diag
#check @MainTrack.Chain.Diag.map
#check @MainTrack.Chain.full
#check @MainTrack.Twr.Tower
#check @MainTrack.Twr.pict
#print axioms MainTrack.Chain.rule_action
#print axioms MainTrack.Twr.tower_rule
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
#check @Respects.exists_unique
#check @Respects.value
#print axioms Respects.exists_unique
#print axioms Respects.value
end TrackA
