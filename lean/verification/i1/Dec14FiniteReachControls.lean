import LogicUnity.CrossRepo.RawFiniteReach
import LogicUnity.CrossRepo.RawFixedShadowBarrier

open LogicUnity.CrossRepo
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawNodeProjection RawPointerWords RawFiniteReach

private def pureQuery (w q : Word) (ok : Allowed w) (baseQ : 2≤(encode q).length) : Bool :=
  rankFreeReachQuery (encode w) (encode q) (encode_valid_iff.2 ok)
    (pure_stable (encode_valid_iff.2 ok) (encode_pure ok)) baseQ

/-- info: true -/
#guard_msgs in
#eval pureQuery [0,3,0,0,4] [0,3,0,0,3,0,0]
  (encode_valid_iff.1 (valid_iff_syntax.2 (by decide))) (by decide)

/-- info: false -/
#guard_msgs in
#eval pureQuery [0,3,0,0,3] [0,3,0,0,3,0,0]
  (encode_valid_iff.1 (valid_iff_syntax.2 (by decide))) (by decide)

/-- info: false -/
#guard_msgs in
#eval pureQuery [0,0,4,5] [0,0,4,0,4]
  (encode_valid_iff.1 (valid_iff_syntax.2 (by decide))) (by decide)

/-- info: true -/
#guard_msgs in
#eval pureQuery [0,0,4,5] [0,0,4,0,6]
  (encode_valid_iff.1 (valid_iff_syntax.2 (by decide))) (by decide)
