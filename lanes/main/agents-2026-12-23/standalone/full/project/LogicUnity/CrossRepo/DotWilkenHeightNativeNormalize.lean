-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightNativeNormalize; 13 of 126 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightLocal

/-! # DotWilkenHeightNativeNormalize

1 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`pin_eq_baseOf`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one grid_mono on_grid)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

theorem pin_eq_baseOf {k v x : O} (kp : 0<k) (vd : k∣v) (vx : v≤x) :
    pin v k x=baseOf k x := by
  obtain ⟨i,e⟩ := on_grid kp (dvd_zero _) vd zero_le
  simp only [zero_add] at e
  have H := slot_split (k:=k) vx
  let r := rem v k x
  have j : v+k*slot v k x=k*(i+slot v k x) := by rw [e,mul_add]
  change pin v k x+r=x at H
  change pin v k x=k*(i+slot v k x) at j
  calc
    pin v k x = k*(i+slot v k x) := j
    _ = baseOf k (k*(i+slot v k x)+r) := (baseOf_mul_add kp (i+slot v k x) r (rem_lt (v:=v) (x:=x) kp)).1.symm
    _ = baseOf k x := congrArg (baseOf k) (j ▸ H)

end LogicUnity.CrossRepo.DotWilkenHeight
