import LogicUnity.CrossRepo.JointPinsClosureHorizonLayer

open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureLimitHorizon

#check gap_nested_interior
#check gap_nested_roof
#check NestedRoof.through
#check gap_beyond_max_cover
#check gap_far_roof
#check gap_beyond_first_layer
#print axioms blockThrough_of_protected_limit
#print axioms long_pin_block_above_of_horizon_le
#print axioms SealedInterior.protectedThroughAct_of_roof
#print axioms CofinalCover.exclude
#print axioms MaxCover.no_seal
#print axioms IntervalCover.exact
#print axioms InteriorRoof.local_seal
#print axioms InteriorRoof.relative_roof
#print axioms NestedRoof.level
#print axioms RoofBand.stop
#print axioms NestedRoof.fixed
#print axioms NestedRoof.through
#print axioms gap_beyond_max_cover
#print axioms gap_far_roof
#print axioms ProtectedBelow.test_last
#print axioms FarRoof.fixed
#print axioms FixedBelow.further
#print axioms gap_beyond_first_layer
