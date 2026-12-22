import LogicUnity.CrossRepo.RoadMixedMinimaLeftover
import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RealizeTapePointwise LogicUnity.CrossRepo.RoadMixedMinima
#print Width.level
#check @Width.pair_square
#check @Width.hit_iff
#check @Width.Hit.period
#check @RealizeRowSolver.sig_eq
#check @stem_least
#check @Width.red_eq
#check @Proofs.III25.SourceTable.next
#check @returns_sixteen
#check @Four.jump
#check @AppDyadicCritical.shiftWord_eval
#check @numeral_at
#check @Triple.back
#check @AppFiniteCriticalAction.sigN_project
example : pairWord 1 16 = AppDyadicCritical.shiftWord 65533 := rfl
example : pairWord 4 16 = AppDyadicCritical.shiftWord 65519 := rfl
example : Width.level 16 = 257 := rfl
