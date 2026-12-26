-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightExpandAux; 86 of 112 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightProject

/-! # DotWilkenHeightExpandAux

11 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`pin_coords`, `rem_eq_zero_iff`, `kIndex_zero`, `lower_pin`, `lower_split`, `chart_anchors`, `chart_dvd`,
`dvd_le_pin`, `residual_from_root`, `expandCover`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon native_kappa_gt_one on_grid grid_mono)

open RnKappaIndex (laws)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnSerialCalibration (rows_le rows_refl rows2_rows1)

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoCovering lemma_2_4_1_imp_2)

theorem pin_coords {v k x : O} (kp : 0<k) :
    slot v k (pin v k x)=slot v k x ∧ rem v k (pin v k x)=0 := by
  simpa only [add_zero,pin] using chart_coords (v:=v) (q:=slot v k x) (r:=0) kp

theorem rem_eq_zero_iff {v k x : O} (kp : 0<k) (dv : k∣v) (vx : v≤x) :
    rem v k x=0 ↔ k∣x := by
  constructor
  · intro r
    have e := slot_split (k:=k) vx
    rw [r,add_zero] at e
    exact e ▸ pin_dvd dv
  · intro dx
    obtain ⟨q,rfl⟩ := on_grid kp dv dx vx
    simpa only [add_zero] using (chart_coords (v:=v) (q:=q) (r:=0) kp).2

theorem kIndex_zero {rows : Rows} (hR : presents (·≤2) false rows) :
    kIndex 0=0 := by
  have h := kIndex_kappaVal hR (zero_lt_canonicalAnswer_two : 0<A)
  rwa [kappaVal_zero hR] at h

theorem kIndex_pos {rows : Rows} (hR : presents (·≤2) false rows)
    {x : O} (p : 0<x) : 0<kIndex x := by
  by_contra! np
  have e : kIndex x=0 := le_antisymm np zero_le
  have b := le_lhVal_of_kIndex_eq hR zero_lt_canonicalAnswer_two e
  rw [lhVal_zero] at b
  exact p.not_ge b

theorem lower_pin {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (kp : 0<kappaVal rows α) :
    lowerChart rows α v (pin v (kappaVal rows α) x) = α*slot v (kappaVal rows α) x := by
  have e := pin_coords (v:=v) (x:=x) kp
  rw [lowerChart,e.1,e.2,kIndex_zero hR,add_zero]

theorem lower_split {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (kp : 0<kappaVal rows α) :
    lowerChart rows α v x =
      lowerChart rows α v (pin v (kappaVal rows α) x)+
        kIndex (rem v (kappaVal rows α) x) := by
  rw [lower_pin hR kp]
  rfl

theorem chart_anchors {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (ep : (ω:O)^α=α) :
    liftChart rows α v (lowerChart rows α v (pin v (kappaVal rows α) x)) =
      pin v (kappaVal rows α) x := by
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  rw [lower_pin hR kp,←add_zero (α*slot v (kappaVal rows α) x),
      lift_mul_add ap,kappaVal_zero hR,add_zero]
  rfl

theorem chart_dvd {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (ap : 0<α) (vd : kappaVal rows α∣v) (xd : α∣x) :
    kappaVal rows α∣liftChart rows α v x := by
  obtain ⟨q,rfl⟩ := xd
  rw [←add_zero (α*q),lift_mul_add ap,kappaVal_zero hR,add_zero]
  exact dvd_add vd (dvd_mul_right _ _)

theorem dvd_le_pin {v k x z : O} (kp : 0<k) (vd : k∣v) (zd : k∣z)
    (vz : v≤z) (zx : z≤x) : z≤pin v k x := by
  obtain ⟨q,eq⟩ := on_grid kp vd zd vz
  have s := slot_split (k:=k) (vz.trans zx)
  have r : q ≤ slot v k x := by
    by_contra! h
    have qq := cell_order (v:=v) (s:=0) kp (rem_lt (v:=v) (x:=x) kp) h
    rw [add_zero,←eq] at qq
    change pin v k x+rem v k x<z at qq
    rw [s] at qq
    exact qq.not_ge zx
  exact eq.trans_le ((grid_mono kp v).monotone r)

theorem residual_from_root {rows : Rows} (hR : presents (·≤2) false rows)
    {α u r : O} (aa : α<A) (ep : (ω:O)^α=α) (ud : kappaVal rows α∣u)
    (rk : r<kappaVal rows α) :
    rows 1 (u+kappaVal rows (kIndex r)) (u+r) := by
  rcases eq_zero_or_pos r with rfl|pr
  · rw [kIndex_zero hR,kappaVal_zero hR]
    exact rows_refl hR (by decide) (by decide) _
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let j := kIndex r
  have ja := (lt_kappaVal_iff_kIndex_lt hR aa).mp rk
  have jA := ja.trans aa
  have jp := kIndex_pos hR pr
  have wpos : 0<kappaVal rows j := (zero_le (a:=kappaVal rows 0)).trans_lt
    (kappaVal_strictMono hR jp jA)
  have wr : kappaVal rows j≤r := kappaVal_le_of_kIndex_eq hR jA rfl
  have rs : rows 1 (kappaVal rows j) r :=
    (laws hR).between (kappaVal_spec hR jA).2.1.1 wr (le_lhVal_of_kIndex_eq hR jA rfl)
  obtain ⟨q,e⟩ := ud
  rw [e]
  exact (smallInterval_recurrence hR a1 aa ai q _ _ wpos wr rk.le).1.mpr rs

noncomputable def expandCover (rows : Rows) (α v : O) (g : O→O) (z : O) : O :=
  liftChart rows α v (g (lowerChart rows α v (pin v (kappaVal rows α) z))) +
    rem v (kappaVal rows α) z

end LogicUnity.CrossRepo.DotWilkenHeight
