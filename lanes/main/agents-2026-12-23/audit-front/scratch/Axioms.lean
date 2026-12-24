import LogicUnity.CrossRepo.RoadCrossRootMainBenchMfrEx
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTorFamily
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTorLocate
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwrProgram
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdRefl
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdStage
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCrdHold
open LogicUnity.CrossRepo
#print axioms MainMfr.reduce
#print axioms MainMfr.cop_iff
#print axioms MainMfr.movers_uniform
#print axioms MainMfr.movers_front_all
#print axioms MainMfr.front_sound
#print axioms MainMfr.front_primrec
#print axioms MainMfr.jumps_primrec
#print axioms MainMfr.same_front
#print axioms MainMfr.high_front
#print axioms MainMfr.closed_bound
#print axioms MainMfr.exD_least
#print axioms MainTrack.Twr.low_iff
#print axioms MainTrack.Twr.tower_rule
#print axioms MainTrack.Twr.Plan.program
#print axioms MainTrack.Twr.shove_least
#print axioms MainTrack.Twr.tower_laws
#print axioms MainTrack.Twr.locate_iff
#print axioms MainTrack.Twr.common
#print axioms MainTrack.Twr.towerOrd_frame
#print axioms MainTrack.Twr.towerOrd_whole
#print axioms MainTrack.Twr.towerOrd_reached
#print axioms MainTrack.Twr.towerOrd_wf
#print axioms MainTrack.Twr.towerOrd_least_fails
#print axioms MainTrack.Twr.towered_into
#print axioms MainCoitPart.next_iff
#print axioms MainCoitPart.aleph_fails
#print axioms MainCoitPart.inner_fails
#print axioms MainCoitPart.reg_los
#print axioms MainCoitPart.sing_los
#print axioms MainCoitPart.one_step
#print axioms MainCoitPart.measure_first
#check @MainCoitPart.next_iff
#check @MainCoitPart.sing_los
#check @MainCoitPart.one_step
