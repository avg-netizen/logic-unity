import LogicUnity.CrossRepo.RoadCrossRootMainPlainJThm
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJMeas
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJJump
open LogicUnity.CrossRepo.PlainMeas
example : JClauses.{0} := j_clauses
example : LevelsAgree.{0} := levels_agree
example : OneMeasureJ.{0} := one_measure_J
example : CondensationJ.{0} := condensation_J
example : MeasurableIff.{0} := measurable_iff
example : OmegaDiffers.{0} := omega_differs
#check @normalIn_J
#check @Jh.kj_pow
#check @levels_differ
#print axioms j_clauses
#print axioms levels_agree
#print axioms normalIn_J
#print axioms one_measure_J
#print axioms condensation_J
#print axioms measurable_iff
#print axioms omega_differs
#print axioms Jh.kj_pow
#print axioms levels_differ
