import LogicUnity.CrossRepo.RoadCrossRootMainPlainIdxProof
open LogicUnity.CrossRepo.PlainMeas
universe u v w w'
example : IndexMaps.{v, w, w'} := index_maps
example : IndexCompose.{v, w} := index_compose
example : IndexAut.{v, w} := index_aut
example : SystemMaps.{v, w} := system_maps
example : IndexSigma.{u} := index_sigma
example : StartSigma.{u} := start_sigma
example : IndexAll.{u} := index_all
example : NotAll.{u} := not_all
example : RationalShift.{u} := rational_shift
example : NotInRange.{v, w} := not_in_range
example : CriticalPoint.{u} := critical_point
example : WfCountable.{u} := wf_countable
example : WfOmegaOne.{u} := wf_omega_one
example : ExistFinite.{v} := exist_finite
example : ExistLarge.{u} := exist_large
#print axioms index_maps
#print axioms index_compose
#print axioms index_aut
#print axioms system_maps
#print axioms index_sigma
#print axioms start_sigma
#print axioms index_all
#print axioms not_all
#print axioms rational_shift
#print axioms not_in_range
#print axioms critical_point
#print axioms wf_countable
#print axioms wf_omega_one
#print axioms exist_finite
#print axioms exist_large
#print axioms wf_of_countable
