-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightBarGeometry; 64 of 85 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallChart
import LogicUnity.CrossRepo.RnCarlsonRow2Recurrence

/-! # DotWilkenHeightBarGeometry

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`bar_left`, `bar_down`, `bar_rowone`, `rowTwo_nuVal_iff_mem_bar_dvd`, `native_no_external_second_bar`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon)

open RnCarlsonRow2Recurrence RnKappaRecursion

open RnKappaIndex (laws)

open RnSerialCalibration (rows2_rows1)

open RnRowKComponents (rootK_le rootK_eq_of_rowK rootK_eq_self_iff)

theorem bar_left {rows : Rows} {α ξ x : O} (h : x∈blockJBar rows α ξ) :
    nuVal rows α ξ≤x := by
  unfold blockJBar at h
  split_ifs at h <;> exact h.1

theorem bar_down {rows : Rows} {α ξ x y : O} (hy : y∈blockJBar rows α ξ)
    (vx : nuVal rows α ξ≤x) (xy : x≤y) : x∈blockJBar rows α ξ := by
  unfold blockJBar at hy ⊢
  split_ifs at hy ⊢ <;> exact ⟨vx,by first | exact xy.trans_lt hy.2 | exact xy.trans hy.2⟩

theorem bar_bound {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ x : O} (a1 : 1<α) (aa : α<A) (ai : RnCarlsonRecurrence.AddIndecomp α)
    (ξμ : ξ≤muVal rows α) (hx : x∈blockJBar rows α ξ) :
    x<lh2 rows (nuVal rows α ξ) + kappaVal rows α := by
  unfold blockJBar at hx
  split_ifs at hx with sl
  · rw [←nuVal_succ_eq_lh2_add_kappa hR a1 aa ai sl]
    exact hx.2
  · rw [le_antisymm ξμ (not_lt.mp sl)]
    exact hx.2.trans_lt (lhVal_lt_lh2_muVal_add_kappa hR a1 aa ai)

theorem bar_rowone {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ x : O} (a1 : 1<α) (aa : α<A) (ai : RnCarlsonRecurrence.AddIndecomp α)
    (ξμ : ξ≤muVal rows α) (hx : x∈blockJBar rows α ξ) :
    rows 1 (nuVal rows α ξ) x := by
  have Ci := (mem_compI_iff_exists_blockJBar hR a1 aa ai).2 ⟨ξ,ξμ,hx⟩
  obtain ⟨V,D,M⟩ := nuVal_mem_nuSet hR a1 aa ai ξμ
  exact (laws hR).between (isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai V D M).1
    (bar_left hx) Ci.2

theorem rowTwo_nuVal_iff_mem_bar_dvd {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ x : O} (a1 : 1<α) (aa : α<A) (ai : RnCarlsonRecurrence.AddIndecomp α)
    (ξμ : ξ≤muVal rows α) :
    rows 2 (nuVal rows α ξ) x ↔ x∈blockJBar rows α ξ ∧ kappaVal rows α∣x := by
  let k := kappaVal rows α
  let v := nuVal rows α ξ
  let L := lh2 rows v
  have o := rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ (δ:=x)
  constructor
  · intro r
    exact ⟨blockJ_subset_blockJBar hR a1 aa ai ξμ (o.1 r).1,(o.1 r).2⟩
  · rintro ⟨hx,xd⟩
    have lim := bar_bound hR a1 aa ai ξμ hx
    have dL := (nuVal_le_lh2_le_lhVal hR a1 aa ai ξμ).2.2
    obtain ⟨q,e⟩ := dL
    obtain ⟨j,h⟩ := xd
    have kp := (RnCarlsonRecurrence.kappaVal_add_indecomp_iff hR (zero_lt_one.trans a1) aa).2 ai |>.1
    have z : k*j<k*(q+1) := by simpa only [h,e,mul_add_one] using lim
    have jq : j≤q := Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ kp).1 z)
    have cut : x≤L := h.trans_le (((mul_le_mul_iff_right₀ kp).2 jq).trans e.symm.le)
    exact o.2 ⟨⟨bar_left hx,cut⟩,h ▸ dvd_mul_right _ _⟩

theorem native_no_external_second_bar {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ x y : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (xv : x<nuVal rows α ξ) (yJ : y∈blockJBar rows α ξ) : ¬ rows 2 x y := by
  intro h
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let v := nuVal rows α ξ
  have S := nuVal_mem_nuSet hR a1 aa ai ξμ
  have x1 := (laws hR).between (rows2_rows1 hR h) xv.le (bar_left yJ)
  have xd := dvd_of_rowOne_dvd hR a1 aa ai S.2.1 x1
  have yd := dvd_of_rowTwo_dvd hR a1 aa ai xd h
  have vr := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).2 ⟨yJ,yd⟩
  have vroot : RnRowKComponents.rootK rows 2 v=v :=
    (rootK_eq_self_iff hR (by decide) (by decide) _).mpr S.2.2
  have eq := (rootK_eq_of_rowK hR (k:=2) (by decide) (fun _ _ j=>j) vr).symm.trans vroot
  have le := rootK_le _ h
  rw [eq] at le
  exact xv.not_ge le

end LogicUnity.CrossRepo.DotWilkenHeight
