-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightPullForward; 56 of 246 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightExpandAux

/-! # DotWilkenHeightPullForward

3 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`native_source_dvd_of_reach_lift`, `lower_rhoPin`, `expand_root`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one Pull rel1 rel2 grid_mono)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnKappaIndex (laws)

open RnSerialCalibration (rows_le)

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnCarlson2016Part1Sec2 (IsRhoClosed lemma_2_2_3_f0 fOp_zero)

theorem native_source_dvd_of_reach_lift {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x b : O} (aa : α<A) (ep : (ω:O)^α=α) (vd : kappaVal rows α∣v)
    (vx : v≤x) (xb : x<liftChart rows α v b) (r : rows 1 x (liftChart rows α v b)) :
    kappaVal rows α∣x := by
  let k := kappaVal rows α
  let q := slot v k x
  let t := rem v k x
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have ga := Ordinal.mod_lt b ap.ne'
  have xd : v+k*q+t=x := slot_split vx
  have opl : q ≤ b/α := by
    by_contra! nq
    have z := cell_order (v:=v) (s:=t) kp (kappaVal_strictMono hR ga aa) nq
    exact xb.not_gt (z.trans_eq xd)
  rcases opl.lt_or_eq with l|e
  · have hxb : x<v+k*(q+1) := by
      rw [←xd,mul_add_one,←add_assoc]
      exact (add_lt_add_iff_left _).mpr (rem_lt kp)
    have mb : v+k*(q+1)≤liftChart rows α v b :=
      ((grid_mono kp v).monotone (Order.add_one_le_of_lt l)).trans le_self_add
    exact dvd_of_rowOne_dvd hR a1 aa ai (dvd_add vd (dvd_mul_right _ _))
      ((laws hR).between r hxb.le mb)
  · rw [e] at xd
    have d : k∣v+k*(b/α) := dvd_add vd (dvd_mul_right _ _)
    by_contra no
    obtain ⟨i,h⟩ := d
    have pt : 0<t := pos_iff_ne_zero.mpr fun hz => no
      (by rw [←xd,hz,add_zero,h]; exact dvd_mul_right _ _)
    have lt : t<kappaVal rows (b%α) := (add_lt_add_iff_left _).mp (xd.trans_lt xb)
    change rows 1 x (v+k*(b/α)+kappaVal rows (b%α)) at r
    rw [←xd,h] at r
    exact (kappaVal_spec hR (ga.trans aa)).1 _ lt
      ((smallInterval_recurrence hR a1 aa ai i _ _ pt lt.le
        (kappaVal_strictMono hR ga aa).le).1.mp r)

theorem lower_rhoPin {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (ep : (ω:O)^α=α) :
    rhoPin α (lowerChart rows α v x)=lowerChart rows α v (pin v (kappaVal rows α) x) := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have lt := (lt_kappaVal_iff_kIndex_lt hR aa).1 (rem_lt (v:=v) (x:=x) kp)
  rw [lower_split hR kp,lower_pin hR kp,(rhoPin_coords lt).1]

theorem expand_root {rows : Rows} (hR : presents (·≤2) false rows)
    {α v z : O} (aa : α<A) (ep : (ω:O)^α=α) (vd : kappaVal rows α∣v)
    (vz : v≤z) (zd : kappaVal rows α∣z) (g : O→O) :
    liftChart rows α v (lowerChart rows α v z)=z ∧
      expandCover rows α v g z=liftChart rows α v (g (lowerChart rows α v z)) := by
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have rz := (rem_eq_zero_iff kp vd vz).mpr zd
  have p := slot_split (k:=kappaVal rows α) vz
  rw [rz,add_zero] at p
  refine ⟨?_,?_⟩
  · have H := chart_anchors (v:=v) (x:=z) hR aa ep
    rwa [p] at H
  · rw [expandCover,p,rz,add_zero]

end LogicUnity.CrossRepo.DotWilkenHeight
