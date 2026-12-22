import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RealizeQiTrace
open LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
#check @RealizeRowSolver.check_iff
#print AppFiniteSourceSupply.Row
#check @RealizeRowSolver.solve_iff
#check @RealizeRowSolver.passes
#print RealizeTapeRecognition.test
#check @RealizeTapeRecognition.check_iff
#check @valid_iff_syntax
#print Raw.comp
#print RealizeQiTrace.requests
#check @RealizeRowSolver.cut
#print RealizeRowSolver.witness
