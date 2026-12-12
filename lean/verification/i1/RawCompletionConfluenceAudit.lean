import LogicUnity.CrossRepo.RawCompletionConfluence

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawCompletionConfluence

private def twoLive : Pat :=
  base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,5,6],2),
    ([0,1,4,6,7],2),([0,1,4,7,8],2)]

example : (fullcomp twoLive 6).length=9 := by decide
example : (fullcomp twoLive 7).length=9 := by decide
example : (canonical twoLive).length=11 := by decide
example : fullcomp (fullcomp twoLive 6) 9=canonical twoLive := by decide
example : fullcomp (fullcomp twoLive 7) 6=canonical twoLive := by decide

#print axioms exchange
#print axioms confluence
#print axioms unique_complete
#print axioms canonical_limit
