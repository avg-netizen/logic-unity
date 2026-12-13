import LogicUnity.CrossRepo.RawSeatedRoots

/-! Integrator's pin for A-R965: the one valid pattern with two rows above the
base that no earlier class covered has a rank, stated on literal rows, and the
general theorem it comes from. -/
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo

theorem p2_has_rank :
    ∃ α,HasRankRaw [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,4,5],1)] α :=
  RawSeatedRoots.p2_literal_ranked

theorem seated_patterns_have_rank {P : Pat} (v : RawBLPWellFormed.Valid P)
    (h : RawSeatedRoots.Seated P) : ∃ α,HasRankRaw P α :=
  RawSeatedRoots.seated_ranked v h

#print axioms p2_has_rank
#print axioms seated_patterns_have_rank
