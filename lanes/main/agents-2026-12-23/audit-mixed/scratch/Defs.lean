import LogicUnity.CrossRepo.RoadCrossRootMainStage0
import LogicUnity.CrossRepo.RoadCrossRootMainStage2b
import LogicUnity.CrossRepo.RealizeTapeRecognition
import LogicUnity.CrossRepo.BOPathPositionLV
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
import LogicUnity.CrossRepo.RoadMixedPage
/-! The definitions behind the statements read in audit-mixed. -/
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RealizeTapeRecognition LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Calc
set_option pp.fullNames false
#print Alexander313.Carlson.IsominimalOrdinalSet
#print Alexander313.Carlson.coreBound
#print axioms Alexander313.Carlson.isominimal_core_iff_lt
section
open Alexander313.Carlson
#print Str.ofOrdinals
#print Str.IsIso
#print R1
#print R2
#print Str
end
#print Admitted
open RealizeTapeRecognition in
#check @sound
#check @LogicUnity.CrossRepo.RealizeTapeRecognition.test
#check @large_mem
#print LogicUnity.CrossRepo.RoadCrossRoot.accepts
#print LogicUnity.CrossRepo.RoadCrossRoot.denotes
#print LogicUnity.CrossRepo.BOPath.Successor.Names
#check @LogicUnity.CrossRepo.RoadCrossRoot.spectrum
#check @RealizeTapeRecognition.named
#print RealizeAbstractTables.gamma
#print Alexander313.Carlson.family
#check @codeName_spec
#check @recognized
