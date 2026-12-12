import LogicUnity.CrossRepo.RawValidCallOrder

open LogicUnity.CrossRepo RawBLPWellFormed

#check valid_iff_syntax
#check copiedWith_valid
#check limit_E_total
#check chain_stops
#check inserted_sort
#check completed_even
#check completed_odd
#check fullcomp_post
#check M_valid
#check required_valid_call
#check ranked_iff_literal_order
#check universal_literal_order_iff

example : Valid WideCompletionWord.seed :=
  valid_iff_syntax.mpr OmegaLinedSeeds.wide_syntax

example : Valid LogicUnity.Lanes.AstraA.Named.init :=
  valid_iff_syntax.mpr OmegaLinedSeeds.init_syntax

example : Valid LogicUnity.Lanes.AstraA.Named.bo :=
  valid_iff_syntax.mpr OmegaLinedSeeds.bo_syntax

#print axioms M_valid
#print axioms required_valid_call
#print axioms universal_literal_order_iff
