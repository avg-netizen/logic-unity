import LogicUnity.CrossRepo.RoadCrossRootMainPlainIterProof
open LogicUnity.CrossRepo.PlainMeas
universe u v w
example : IteratesExistAll.{u} := iterates_exist_all
example : IteratesUniqueAll.{v, w} := iterates_unique_all
example : IterationsExistAll.{u} := iterations_exist_all
example : IterationsUniqueAll.{v, w} := iterations_unique_all
example : IteratesAgree.{u} := iterates_agree
example : IterationsAgree.{u} := iterations_agree
example : ConstantOld.{v, w} := constant_old
example : ConstantNew.{u, w} := constant_new
#print axioms iterates_exist_all
#print axioms iterates_unique_all
#print axioms iterations_exist_all
#print axioms iterations_unique_all
#print axioms iterates_agree
#print axioms iterations_agree
#print axioms constant_old
#print axioms constant_new
#print axioms level_exist_of_all
#print axioms iterates_exist_card
#print axioms trivial_iterate
