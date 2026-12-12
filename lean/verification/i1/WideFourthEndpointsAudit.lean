import LogicUnity.CrossRepo.WideFourthEndpoints

open LogicUnity.CrossRepo.WideFourthEndpoints

#print axioms LogicUnity.CrossRepo.WideWarmNormalize.actual_to_mixed_exact
#print axioms LogicUnity.CrossRepo.WideRenewalCarry.actual_cold_carries_exact
#print axioms LogicUnity.CrossRepo.WideFourthEndpoints.thirdMixed_spec
#print axioms LogicUnity.CrossRepo.WideFourthEndpoints.fourthCold_is_limit
#print axioms LogicUnity.CrossRepo.WideFourthEndpoints.seed_rank_iff_fourth_cold

#eval (thirdMixed? 0 0 (0,(0,PUnit.unit)) 0 (0,PUnit.unit) 0).map List.length
#eval (fourthCold? 0 0 (0,(0,PUnit.unit)) 0 (0,PUnit.unit) 0 0 (0,PUnit.unit)).map List.length
