-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightNativeGeometry; 46 of 124 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightExpandAux

/-! # DotWilkenHeightNativeGeometry

1 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`native_strict_chart_source`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one grid_mono on_grid)

open RnKappaIndex (laws)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnSerialCalibration (rows2_rows1 rows_le)

open RnRowKComponents (rootK_le rootK_eq_of_rowK rootK_eq_self_iff)

theorem native_strict_chart_source {rows : Rows} (hR : presents (·≤2) false rows)
    {α v a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ab : a<b)
    (r : rows 1 (liftChart rows α v a) (liftChart rows α v b))
    (vd : kappaVal rows α∣v) : α∣a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  let k := kappaVal rows α
  let p := liftChart rows α v
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  by_contra! no
  have pr : 0<a%α := pos_iff_ne_zero.mpr fun h =>
    no ((RnCarlson2016Part1Sec2.rem_eq_zero_iff_dvd ap).mp h)
  have qle : a/α≤b/α := by
    by_contra! gt
    have lt := cell_order (v:=0) (s:=a%α) ap (Ordinal.mod_lt b ap.ne') gt
    simp only [zero_add,Ordinal.div_add_mod] at lt
    exact ab.not_gt lt
  have pos := (zero_le (a:=kappaVal rows 0)).trans_lt
    (kappaVal_strictMono hR pr ((Ordinal.mod_lt a ap.ne').trans aa))
  have lt : kappaVal rows (a%α)<k := kappaVal_strictMono hR (Ordinal.mod_lt _ ap.ne') aa
  rcases qle.lt_or_eq with q|q
  · let u := v+k*(a/α+1)
    have au : p a<u := by
      change (v+k*(a/α))+kappaVal rows (a%α)<v+k*(a/α+1)
      rw [mul_add_one,←add_assoc]
      exact (add_lt_add_iff_left _).mpr lt
    have ub : u≤p b :=
      ((grid_mono kp v).monotone (Order.add_one_le_of_lt q)).trans le_self_add
    have d := dvd_of_rowOne_dvd hR a1 aa ai (dvd_add vd (dvd_mul_right _ _))
      ((laws hR).between r au.le ub)
    have rm := (rem_eq_zero_iff kp vd (chart_base_le rows α v a)).mpr d
    have e := (chart_coordinates hR (v:=v) (x:=a) aa ep).2
    exact pos.ne' (e.symm.trans rm)
  · have rlt : a%α<b%α := by
      apply (add_lt_add_iff_left (α*(b/α))).mp
      exact ((congrArg (·+a%α) (congrArg (α*·) q.symm)).trans
        (Ordinal.div_add_mod a α)).trans_lt (ab.trans_eq (Ordinal.div_add_mod b α).symm)
    have dr : k∣v+k*(b/α) := dvd_add vd (dvd_mul_right _ _)
    obtain ⟨i,e⟩ := dr
    change rows 1 (v+k*(a/α)+kappaVal rows (a%α)) (v+k*(b/α)+kappaVal rows (b%α)) at r
    rw [q,e] at r
    have z := (smallInterval_recurrence hR a1 aa ai i _ _ pos
      (kappaVal_strictMono hR rlt ((Ordinal.mod_lt b ap.ne').trans aa)).le
      (kappaVal_strictMono hR (Ordinal.mod_lt b ap.ne') aa).le).1.mp r
    exact (kappaVal_spec hR ((Ordinal.mod_lt b ap.ne').trans aa)).1 _
      (kappaVal_strictMono hR rlt ((Ordinal.mod_lt b ap.ne').trans aa)) z

end LogicUnity.CrossRepo.DotWilkenHeight
