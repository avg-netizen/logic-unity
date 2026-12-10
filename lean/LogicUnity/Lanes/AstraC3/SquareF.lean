import LogicUnity.Lanes.AstraC3.LineCuts

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def pre : Fin 5 → List Sym := ![[.lmark],[.lmark,.f],[.lmark,.t],[.lmark,.f,.f],[.lmark,.f,.t]]
private def p (i : Fin 5) := pre i ++ [.f,.f]

private def u0 : List Sym := [.d0,.d0,.d0,.d1,.rmark]
private def v0 : List Sym := [.d2,.d1,.d2,.d2,.rmark]
private def w01 : List (Rule × ℕ) := [
  (.f0,3),(.f0,2),(.f0,1),(.f0,4),(.f0,3),(.f0,2),(.f0,5),(.f0,4),(.f0,3),(.f1,6),(.f0,5),(.f0,4),
  (.l0,0),(.t0,1),(.t0,2),(.t0,3),(.l1,0),(.f1,2),(.f0,1),(.t1,3),(.f2,2),(.l0,0),(.t1,1),(.l2,0),
  (.tR,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.tR,8),
  (.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.f2,7),(.t1,6),
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,10),(.f2,9),(.f1,8),(.t0,7),(.f1,6),(.f0,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),
  (.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.t1,1),(.l2,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,10),(.f2,9),(.t1,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),
  (.fR,11),(.fR,10),(.tR,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,10),(.tR,9),
  (.f2,8),(.t1,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,9),(.fR,8),(.fR,7),
  (.fR,6),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),
  (.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),
  (.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),
  (.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.fR,8),
  (.tR,7),(.t2,6),(.tR,7)]
private theorem runw01 : runDerivation w01 (p 1 ++ u0) = some (p 1 ++ v0) := by decide
private def posw01 : Rule → ℕ
  | .fR => 9
  | .tR => 9
  | .f0 => 3
  | .f1 => 6
  | .f2 => 2
  | .t0 => 1
  | .t1 => 3
  | .t2 => 7
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw01 (r : Rule) : (r,posw01 r) ∈ w01 := by cases r <;> decide
private theorem signw01 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 1) u0 v0 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 1)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w01 (p 1 ++ u0) (p 1 ++ v0) runw01 posw01 memw01 hn r hs
private def w03 : List (Rule × ℕ) := [
  (.f0,4),(.f0,3),(.f0,2),(.f0,1),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,6),(.f0,5),(.f0,4),(.f0,3),
  (.f1,7),(.f0,6),(.f0,5),(.f0,4),(.l0,0),(.t0,1),(.t0,2),(.t0,3),(.l1,0),(.f1,2),(.f0,1),(.t1,3),
  (.f2,2),(.l0,0),(.t1,1),(.l2,0),(.tR,10),(.f2,9),(.f1,8),(.f0,7),(.t0,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,10),(.tR,9),(.f2,8),(.t1,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.t2,1),(.l2,0),(.fR,10),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,9),(.fR,8),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),
  (.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),
  (.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),
  (.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),
  (.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),
  (.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),
  (.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),
  (.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),
  (.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),
  (.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),
  (.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),
  (.tR,10),(.f2,9),(.t1,8),(.t2,7),(.fR,10),(.fR,9),(.tR,8)]
private theorem runw03 : runDerivation w03 (p 3 ++ u0) = some (p 3 ++ v0) := by decide
private def posw03 : Rule → ℕ
  | .fR => 10
  | .tR => 10
  | .f0 => 4
  | .f1 => 7
  | .f2 => 2
  | .t0 => 1
  | .t1 => 3
  | .t2 => 6
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw03 (r : Rule) : (r,posw03 r) ∈ w03 := by cases r <;> decide
private theorem signw03 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 3) u0 v0 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 3)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w03 (p 3 ++ u0) (p 3 ++ v0) runw03 posw03 memw03 hn r hs
private def w00 : List (Rule × ℕ) := [
  (.f2,2),(.f1,1),(.f1,3),(.t0,2),(.t2,4),(.t2,3),(.t2,5),(.t2,4),(.l0,0),(.t1,1),(.f2,2),(.f2,3),
  (.l2,0),(.t1,2),(.f1,3),(.f2,1),(.f0,2),(.l1,0),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.fR,11),(.fR,10),(.fR,9),(.tR,8),(.f2,7),
  (.f1,6),(.f0,5),(.fR,8),(.tR,7),(.f2,6),(.fR,7)]
private theorem runw00 : runDerivation w00 (p 0 ++ v0) = some (p 0 ++ u0) := by decide
private def posw00 : Rule → ℕ
  | .fR => 9
  | .tR => 8
  | .f0 => 2
  | .f1 => 1
  | .f2 => 2
  | .t0 => 2
  | .t1 => 1
  | .t2 => 4
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw00 (r : Rule) : (r,posw00 r) ∈ w00 := by cases r <;> decide
private theorem signw00 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    normalGap I (p 0) u0 v0 < 0 := by
  unfold normalGap
  refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 0)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w00 (p 0 ++ v0) (p 0 ++ u0) runw00 posw00 memw00 hn r hs
private def u1 : List Sym := [.d1,.d1,.d1,.rmark]
private def v1 : List Sym := [.d0,.d0,.f,.t,.f,.rmark]
private def w12 : List (Rule × ℕ) := [
  (.f1,3),(.f0,2),(.t0,1),(.t1,4),(.f1,5),(.f2,3),(.f0,4),(.t1,2),(.f0,3),(.l1,0),(.f2,2),(.f0,3),
  (.f1,1),(.t0,2),(.l0,0),(.t1,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,8),(.tR,7),(.f2,6),(.t1,5),(.t2,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,8),
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),
  (.tR,8),(.t2,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,9),(.fR,8),(.fR,7),(.tR,6),(.t2,5),(.f2,4),
  (.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),
  (.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),
  (.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),
  (.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),
  (.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),
  (.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),
  (.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),
  (.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),
  (.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),
  (.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),
  (.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),
  (.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.fR,11),(.fR,10),(.fR,9),(.tR,8),(.f2,7),
  (.f1,6),(.f0,5)]
private theorem runw12 : runDerivation w12 (p 2 ++ u1) = some (p 2 ++ v1) := by decide
private def posw12 : Rule → ℕ
  | .fR => 8
  | .tR => 8
  | .f0 => 2
  | .f1 => 3
  | .f2 => 3
  | .t0 => 1
  | .t1 => 4
  | .t2 => 4
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw12 (r : Rule) : (r,posw12 r) ∈ w12 := by cases r <;> decide
private theorem signw12 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 2) u1 v1 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 2)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w12 (p 2 ++ u1) (p 2 ++ v1) runw12 posw12 memw12 hn r hs
private def w13 : List (Rule × ℕ) := [
  (.f1,4),(.f0,3),(.f0,2),(.f0,1),(.t1,5),(.f1,6),(.f2,4),(.f0,5),(.f1,3),(.f0,2),(.t0,4),(.f1,3),
  (.l0,0),(.t0,1),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),
  (.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),
  (.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),
  (.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),
  (.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),
  (.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),
  (.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),
  (.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),
  (.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),
  (.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),
  (.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.tR,11),
  (.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.fR,11),(.fR,10)]
private theorem runw13 : runDerivation w13 (p 3 ++ u1) = some (p 3 ++ v1) := by decide
private def posw13 : Rule → ℕ
  | .fR => 9
  | .tR => 8
  | .f0 => 3
  | .f1 => 4
  | .f2 => 4
  | .t0 => 4
  | .t1 => 5
  | .t2 => 5
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw13 (r : Rule) : (r,posw13 r) ∈ w13 := by cases r <;> decide
private theorem signw13 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 3) u1 v1 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 3)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w13 (p 3 ++ u1) (p 3 ++ v1) runw13 posw13 memw13 hn r hs
private def w10 : List (Rule × ℕ) := [
  (.f0,2),(.f0,1),(.f0,3),(.f0,2),(.l0,0),(.t0,1),(.l1,0),(.fR,8),(.tR,7),(.f2,6),(.f1,5),(.f0,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),
  (.fR,7),(.fR,6),(.tR,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),
  (.t2,1),(.l2,0),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),
  (.tR,6),(.t2,5),(.f2,4),(.tR,6),(.f2,5),(.fR,6)]
private theorem runw10 : runDerivation w10 (p 0 ++ v1) = some (p 0 ++ u1) := by decide
private def posw10 : Rule → ℕ
  | .fR => 8
  | .tR => 7
  | .f0 => 2
  | .f1 => 5
  | .f2 => 6
  | .t0 => 1
  | .t1 => 4
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw10 (r : Rule) : (r,posw10 r) ∈ w10 := by cases r <;> decide
private theorem signw10 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    normalGap I (p 0) u1 v1 < 0 := by
  unfold normalGap
  refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 0)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w10 (p 0 ++ v1) (p 0 ++ u1) runw10 posw10 memw10 hn r hs
private def u2 : List Sym := [.d0,.d2,.f,.rmark]
private def v2 : List Sym := [.t,.t,.t,.f,.rmark]
private def w22 : List (Rule × ℕ) := [
  (.f0,3),(.f0,2),(.f2,4),(.f1,3),(.t0,1),(.t0,2),(.l1,0),(.f1,2),(.f0,1),(.l0,0),(.fR,7),(.fR,6),
  (.tR,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.tR,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),
  (.l0,0),(.tR,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.fR,7),(.fR,6),(.tR,5),(.t2,4),
  (.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),
  (.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),
  (.f1,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),
  (.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),
  (.f0,1),(.l0,0)]
private theorem runw22 : runDerivation w22 (p 2 ++ u2) = some (p 2 ++ v2) := by decide
private def posw22 : Rule → ℕ
  | .fR => 7
  | .tR => 5
  | .f0 => 3
  | .f1 => 3
  | .f2 => 4
  | .t0 => 1
  | .t1 => 1
  | .t2 => 4
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw22 (r : Rule) : (r,posw22 r) ∈ w22 := by cases r <;> decide
private theorem signw22 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 2) u2 v2 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 2)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w22 (p 2 ++ u2) (p 2 ++ v2) runw22 posw22 memw22 hn r hs
private def w24 : List (Rule × ℕ) := [
  (.f0,4),(.f0,3),(.f2,5),(.f1,4),(.t0,2),(.f1,1),(.t0,3),(.t1,2),(.l0,0),(.t2,1),(.l2,0),(.fR,8),
  (.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),
  (.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),
  (.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),
  (.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),
  (.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),
  (.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),
  (.f2,2),(.t1,1),(.l2,0),(.fR,9)]
private theorem runw24 : runDerivation w24 (p 4 ++ u2) = some (p 4 ++ v2) := by decide
private def posw24 : Rule → ℕ
  | .fR => 8
  | .tR => 6
  | .f0 => 4
  | .f1 => 4
  | .f2 => 5
  | .t0 => 2
  | .t1 => 2
  | .t2 => 1
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw24 (r : Rule) : (r,posw24 r) ∈ w24 := by cases r <;> decide
private theorem signw24 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 4) u2 v2 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 4)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w24 (p 4 ++ u2) (p 4 ++ v2) runw24 posw24 memw24 hn r hs
private def w20 : List (Rule × ℕ) := [
  (.fR,6),(.tR,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),
  (.l2,0),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),
  (.f1,3),(.tR,6),(.f2,5),(.t1,4),(.fR,6)]
private theorem runw20 : runDerivation w20 (p 0 ++ v2) = some (p 0 ++ u2) := by decide
private theorem signw20 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    normalGap I (p 0) u2 v2 ≤ 0 := by
  unfold normalGap
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (zero_le_one.trans (I.eval_first h00 (p 0)))
  exact I.rewrites_matGE hw (runDerivation_sound w20 (p 0 ++ v2) (p 0 ++ u2) runw20) 0 4
private def u3 : List Sym := [.d2,.rmark]
private def v3 : List Sym := [.d1,.f,.rmark]
private def w30 : List (Rule × ℕ) := [
  (.f2,2),(.f1,1),(.l0,0),(.fR,3),(.tR,2),(.t2,1),(.l2,0),(.tR,3),(.t2,2),(.f2,1),(.l1,0),(.tR,4),
  (.f2,3)]
private theorem runw30 : runDerivation w30 (p 0 ++ u3) = some (p 0 ++ v3) := by decide
private theorem signw30 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 ≤ normalGap I (p 0) u3 v3 := by
  unfold normalGap
  refine div_nonneg (sub_nonneg.mpr ?_) (zero_le_one.trans (I.eval_first h00 (p 0)))
  exact I.rewrites_matGE hw (runDerivation_sound w30 (p 0 ++ u3) (p 0 ++ v3) runw30) 0 4
private def w34 : List (Rule × ℕ) := [
  (.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,5),
  (.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),
  (.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),
  (.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),
  (.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),
  (.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),
  (.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),
  (.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),
  (.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),
  (.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),
  (.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),
  (.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),
  (.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),
  (.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),
  (.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),(.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),
  (.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),(.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),
  (.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),
  (.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),(.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),
  (.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),
  (.t0,1),(.l1,0),(.fR,12),(.fR,11),(.fR,10),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),
  (.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),
  (.l2,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.f2,5),(.fR,8),(.fR,7)]
private theorem runw34 : runDerivation w34 (p 4 ++ u3) = some (p 4 ++ v3) := by decide
private def posw34 : Rule → ℕ
  | .fR => 5
  | .tR => 4
  | .f0 => 1
  | .f1 => 3
  | .f2 => 4
  | .t0 => 2
  | .t1 => 3
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw34 (r : Rule) : (r,posw34 r) ∈ w34 := by cases r <;> decide
private theorem signw34 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 4) u3 v3 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 4)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w34 (p 4 ++ u3) (p 4 ++ v3) runw34 posw34 memw34 hn r hs
private def w31 : List (Rule × ℕ) := [
  (.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,5),(.tR,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,5),(.tR,4),
  (.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),(.fR,5),(.fR,4),(.tR,3),
  (.t2,2),(.f2,1),(.l1,0),(.tR,4)]
private theorem runw31 : runDerivation w31 (p 1 ++ v3) = some (p 1 ++ u3) := by decide
private def posw31 : Rule → ℕ
  | .fR => 5
  | .tR => 4
  | .f0 => 2
  | .f1 => 3
  | .f2 => 3
  | .t0 => 1
  | .t1 => 2
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw31 (r : Rule) : (r,posw31 r) ∈ w31 := by cases r <;> decide
private theorem signw31 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    normalGap I (p 1) u3 v3 < 0 := by
  unfold normalGap
  refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 1)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w31 (p 1 ++ v3) (p 1 ++ u3) runw31 posw31 memw31 hn r hs
private def u4 : List Sym := [.t,.t,.t,.rmark]
private def v4 : List Sym := [.d2,.d2,.rmark]
private def w40 : List (Rule × ℕ) := [
  (.tR,5),(.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,5),(.t2,4),(.f2,3),(.t1,2),(.t2,1),(.l2,0),
  (.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.f1,3),
  (.f0,2),(.f0,1),(.l0,0),(.tR,6),(.f2,5),(.t1,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.fR,7),(.fR,6),
  (.fR,5),(.tR,4),(.t2,3),(.tR,4)]
private theorem runw40 : runDerivation w40 (p 0 ++ u4) = some (p 0 ++ v4) := by decide
private def posw40 : Rule → ℕ
  | .fR => 7
  | .tR => 5
  | .f0 => 2
  | .f1 => 1
  | .f2 => 2
  | .t0 => 3
  | .t1 => 2
  | .t2 => 4
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw40 (r : Rule) : (r,posw40 r) ∈ w40 := by cases r <;> decide
private theorem signw40 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 0) u4 v4 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 0)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w40 (p 0 ++ u4) (p 0 ++ v4) runw40 posw40 memw40 hn r hs
private def w41 : List (Rule × ℕ) := [
  (.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),
  (.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),(.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),
  (.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),(.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),
  (.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),
  (.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),(.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),
  (.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),(.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),
  (.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),
  (.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),
  (.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),
  (.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),(.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8),(.tR,7),
  (.t2,6),(.t2,5),(.f2,4),(.f1,3),(.t0,2),(.f1,1),(.l0,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),
  (.t2,2),(.t2,1),(.l2,0),(.tR,8),(.f2,7),(.f1,6),(.t0,5),(.t1,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),
  (.fR,9),(.tR,8),(.t2,7),(.f2,6),(.t1,5),(.t2,4),(.f2,3),(.f1,2),(.f0,1),(.l0,0),(.tR,8),(.f2,7),
  (.f1,6),(.t0,5),(.f1,4),(.t0,3),(.f1,2),(.t0,1),(.l1,0),(.fR,9),(.tR,8),(.t2,7),(.t2,6),(.t2,5),
  (.t2,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,8),(.t2,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.t2,1),(.l2,0),(.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.f2,1),(.l1,0),
  (.tR,10),(.t2,9),(.t2,8),(.f2,7),(.t1,6),(.t2,5),(.f2,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.tR,10),
  (.t2,9),(.f2,8),(.f1,7),(.t0,6),(.f1,5),(.t0,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,11),(.f2,10),
  (.t1,9),(.t2,8),(.t2,7),(.t2,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.f1,1),(.l0,0),(.fR,11),(.fR,10),
  (.tR,9),(.t2,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.t0,2),(.t1,1),(.l2,0),(.tR,10),(.t2,9),
  (.t2,8),(.f2,7),(.t1,6),(.f2,5),(.t1,4),(.f2,3),(.t1,2),(.f2,1),(.l1,0),(.tR,11),(.t2,10),(.f2,9),
  (.f1,8),(.f0,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,11),(.f2,10),(.t1,9),
  (.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.f0,3),(.f0,2),(.t0,1),(.l1,0),(.fR,12),(.fR,11),(.fR,10),
  (.tR,9),(.f2,8),(.f1,7),(.f0,6),(.f0,5),(.f0,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),
  (.f2,7),(.f1,6),(.f0,5),(.t0,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),
  (.f2,5),(.f1,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,8),(.fR,7),(.fR,6),(.tR,5),(.f2,4),(.t1,3),
  (.t2,2),(.t2,1),(.l2,0),(.fR,6),(.fR,5),(.tR,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,5),(.t2,4),
  (.tR,5)]
private theorem runw41 : runDerivation w41 (p 1 ++ u4) = some (p 1 ++ v4) := by decide
private def posw41 : Rule → ℕ
  | .fR => 7
  | .tR => 6
  | .f0 => 1
  | .f1 => 2
  | .f2 => 3
  | .t0 => 2
  | .t1 => 3
  | .t2 => 5
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw41 (r : Rule) : (r,posw41 r) ∈ w41 := by cases r <;> decide
private theorem signw41 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    0 < normalGap I (p 1) u4 v4 := by
  unfold normalGap
  refine div_pos (sub_pos.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 1)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w41 (p 1 ++ u4) (p 1 ++ v4) runw41 posw41 memw41 hn r hs
private def w44 : List (Rule × ℕ) := [
  (.f2,4),(.f1,3),(.f2,5),(.t0,2),(.f1,1),(.t1,4),(.t2,3),(.t2,2),(.l0,0),(.t2,1),(.l2,0),(.fR,7),
  (.fR,6),(.tR,5),(.t2,4),(.t2,3),(.t2,2),(.f2,1),(.l1,0),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),
  (.f0,1),(.l0,0),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.f2,2),(.t1,1),(.l2,0),(.tR,7),(.f2,6),(.f1,5),
  (.f0,4),(.f0,3),(.t0,2),(.f1,1),(.l0,0),(.fR,7),(.tR,6),(.f2,5),(.f1,4),(.t0,3),(.t1,2),(.t2,1),
  (.l2,0),(.fR,7),(.tR,6),(.t2,5),(.f2,4),(.t1,3),(.t2,2),(.f2,1),(.l1,0),(.tR,7),(.f2,6),(.f1,5),
  (.t0,4),(.f1,3),(.f0,2),(.f0,1),(.l0,0),(.fR,7),(.tR,6),(.t2,5),(.t2,4),(.f2,3),(.f1,2),(.t0,1),
  (.l1,0),(.tR,7),(.t2,6),(.f2,5),(.t1,4),(.t2,3),(.f2,2),(.f1,1),(.l0,0),(.tR,7),(.f2,6),(.f1,5),
  (.t0,4),(.f1,3),(.t0,2),(.t1,1),(.l2,0),(.fR,8),(.tR,7),(.t2,6),(.t2,5),(.t2,4),(.f2,3),(.t1,2),
  (.f2,1),(.l1,0),(.tR,8),(.t2,7),(.t2,6),(.f2,5),(.f1,4),(.f0,3),(.f0,2),(.f0,1),(.l0,0),(.tR,8),
  (.t2,7),(.f2,6),(.t1,5),(.f2,4),(.f1,3),(.f0,2),(.t0,1),(.l1,0),(.tR,9),(.f2,8),(.f1,7),(.f0,6),
  (.t0,5),(.f1,4),(.t0,3),(.f1,2),(.f0,1),(.l0,0),(.fR,9),(.tR,8),(.f2,7),(.t1,6),(.t2,5),(.t2,4),
  (.t2,3),(.f2,2),(.t1,1),(.l2,0),(.fR,9),(.fR,8)]
private theorem runw44 : runDerivation w44 (p 4 ++ v4) = some (p 4 ++ u4) := by decide
private def posw44 : Rule → ℕ
  | .fR => 7
  | .tR => 5
  | .f0 => 1
  | .f1 => 3
  | .f2 => 4
  | .t0 => 2
  | .t1 => 4
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0
private theorem memw44 (r : Rule) : (r,posw44 r) ∈ w44 := by cases r <;> decide
private theorem signw44 (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    normalGap I (p 4) u4 v4 < 0 := by
  unfold normalGap
  refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (zero_lt_one.trans_le (I.eval_first h00 (p 4)))
  exact lt_of_not_ge fun hn => no_strict_of_cert I hw h00 w44 (p 4 ++ v4) (p 4 ++ u4) runw44 posw44 memw44 hn r hs

theorem strict_square_f_rank (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) :
    3 ≤ ((leading I .f)^2).rank := by
  have e : linearWord I [.f,.f] = (leading I .f)^2 := by
    change linearWord I ([Sym.f] ++ [Sym.f]) = _
    rw [linearWord_append]
    simp [linearWord,leading,MatrixInterp.eval,pow_two]
  rw [← e]
  apply rank_from_line_cuts I h00 pre [.f,.f]
  intro i j l h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨u0,v0,lt_trans (signw00 I hw h00 hs) (signw01 I hw h00 hs),lt_trans (signw00 I hw h00 hs) (signw03 I hw h00 hs)⟩
  · exact ⟨u1,v1,lt_trans (signw10 I hw h00 hs) (signw12 I hw h00 hs),lt_trans (signw10 I hw h00 hs) (signw13 I hw h00 hs)⟩
  · exact ⟨u2,v2,lt_of_le_of_lt (signw20 I hw h00 hs) (signw22 I hw h00 hs),lt_of_le_of_lt (signw20 I hw h00 hs) (signw24 I hw h00 hs)⟩
  · exact ⟨u3,v3,lt_of_lt_of_le (signw31 I hw h00 hs) (signw30 I hw h00 hs),lt_trans (signw31 I hw h00 hs) (signw34 I hw h00 hs)⟩
  · exact ⟨u4,v4,lt_trans (signw44 I hw h00 hs) (signw40 I hw h00 hs),lt_trans (signw44 I hw h00 hs) (signw41 I hw h00 hs)⟩

end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.strict_square_f_rank
