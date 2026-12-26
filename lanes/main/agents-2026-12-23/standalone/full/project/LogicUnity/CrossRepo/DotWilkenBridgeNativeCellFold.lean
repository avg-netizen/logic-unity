-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold; 99 of 127 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenBridgeBlockFold
import LogicUnity.CrossRepo.NativeMuFirstLevel
import LogicUnity.CrossRepo.RelativeBelowEpsilonCaps

/-! # DotWilkenBridgeNativeCellFold

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold:
`bar_bounds`, `in_bar_lower`, `address_grid_dvd`, `positive_residue_rows`, `grid_row1_same_cell`,
`internal_grid_cannot_cross`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible

open RnCarlsonRecurrence (smallInterval_recurrence)

open RnKappaIndex (laws)

open RnSerialCalibration (rows2_rows1)

open DotWilkenHeight DotWilkenBridgeBlockFold

open NativeMuFirstLevel (eps_limit)

open RelativeBelowEpsilonCaps (addIndec_of_eps)

theorem bar_bounds {R : Rows} {α ξ x y : O} (m : x∈blockJBar R α ξ)
    (vx : nuVal R α ξ≤y) (yx : y≤x) : y∈blockJBar R α ξ := by
  unfold blockJBar at *
  split_ifs at * with H
  · exact ⟨vx,yx.trans_lt m.2⟩
  · exact ⟨vx,yx.trans m.2⟩

theorem in_bar_lower {R : Rows} {α ξ x : O} (m : x∈blockJBar R α ξ) :
    nuVal R α ξ ≤ x := by
  unfold blockJBar at m
  split_ifs at m <;> exact m.1

theorem in_bar_below_core {R : Rows} (hR : presents (·≤2) false R)
    {α ξ x : O} (aA : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal R α)
    (M : x∈blockJBar R α ξ) : x<coreBound := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  exact ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨ξ,ξμ,M⟩).2.trans_lt
    (lhVal_lt_coreBound aA)

theorem address_grid_dvd {R : Rows} (hR : presents (·≤2) false R)
    {α ξ : O} (aA : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal R α) (q : O) :
    kappaVal R α ∣ nuVal R α ξ + kappaVal R α*q := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  exact dvd_add (nuVal_mem_nuSet hR a1 aA ai ξμ).2.1 (dvd_mul_right _ _)

theorem positive_residue_rows {R : Rows} (hR : presents (·≤2) false R)
    {α ξ q r s : O} (aA : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal R α)
    (rp : 0<r) (rs : r≤s) (sk : s≤kappaVal R α) :
    (R 1 (address R α ξ q r) (address R α ξ q s) ↔ R 1 r s) ∧
    (R 2 (address R α ξ q r) (address R α ξ q s) ↔ R 2 r s) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  obtain ⟨j,J⟩ := address_grid_dvd hR aA ep ξμ q
  unfold address
  rw [J]
  exact smallInterval_recurrence hR a1 aA ai j r s rp rs sk

theorem grid_row1_same_cell {R : Rows} (hR : presents (·≤2) false R)
    {α ξ q r : O} (aA : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal R α)
    (qp : 0<q) (_qa : q<α) (rk : r<kappaVal R α)
    (M : address R α ξ q r∈blockJBar R α ξ) :
    R 1 (address R α ξ q 0) (address R α ξ q r) ↔
      rel1 α (α*q) (α*q+kIndex r) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  let v := nuVal R α ξ
  let i := kIndex r
  have ia : i<α := (lt_kappaVal_iff_kIndex_lt hR aA).1 rk
  have rC := rk.trans (kappaVal_lt_coreBound hR aA)
  have Rr := (kIndex_eq_iff_mem_compI hR (ia.trans aA)).1 (rfl : kIndex r=i)
  have rrel : R 1 (kappaVal R i) r := (laws hR).between (kappaVal_spec hR (ia.trans aA)).2.1.1
    Rr.1 Rr.2
  have T : address R α ξ q (kappaVal R i) ≤ address R α ξ q r :=
    (add_le_add_iff_left _).2 Rr.1
  have bar : address R α ξ q (kappaVal R i)∈blockJBar R α ξ :=
    bar_bounds M (le_self_add.trans le_self_add) T
  have eq0 : liftChart R α v (α*q) = address R α ξ q 0 := by
    rw [←add_zero (α*q),lift_mul_add ap,kappaVal_zero hR,add_zero]
    exact (add_zero _).symm
  have eqi : liftChart R α v (α*q+i) = address R α ξ q (kappaVal R i) :=
    lift_mul_add ia
  have flip := (chart_order_reduction_bar hR aA ep ξμ (mul_pos ap qp)
    (eqi.symm ▸ bar) (eqi.symm ▸ in_bar_below_core hR aA ep ξμ bar)).1
  rw [eq0,eqi] at flip
  constructor
  · intro h
    exact flip.2 ((laws hR).between h ((add_le_add_iff_left _).2 zero_le) T)
  · intro H
    have go := flip.1 H
    rcases eq_zero_or_pos r with z | pos
    · subst r
      exact (laws hR).refl _
    · have ki_pos : 0<kappaVal R i := by
        by_contra! nz
        rw [nonpos_iff_eq_zero.1 nz] at rrel
        have W := (kappaVal_spec hR (RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0)).2.1.2
        rw [Nat.cast_zero,kappaVal_zero hR,lhVal_zero] at W
        exact pos.not_ge (W rrel)
      have N := (positive_residue_rows (q:=q) hR aA ep ξμ ki_pos Rr.1 rk.le).1.2 rrel
      exact (laws hR).trans go N

theorem internal_grid_cannot_cross {R : Rows} (hR : presents (·≤2) false R)
    {α ξ q y : O} (aA : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal R α)
    (qp : 0<q) (qa : q<α)
    (hy : nuVal R α ξ + kappaVal R α*(q+1) ≤ y)
    (room : ∀ r < kappaVal R α, address R α ξ q r∈blockJBar R α ξ) :
    ¬ R 1 (address R α ξ q 0) y := by
  have ap := (addIndec_of_eps ep).pos
  have lim := eps_limit ep ap
  obtain ⟨d,j,E⟩ := exact_last_power qp
  have dq : d≤q := (right_le_opow d one_lt_omega0).trans (E ▸ by
    nth_rw 1 [← mul_one ((ω:O)^d)]
    exact mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j))) _)
  have da := dq.trans_lt qa
  let i := d+1
  have ia : i<α := lim.add_one_lt da
  have ik : kappaVal R i<kappaVal R α := kappaVal_strictMono hR ia aA
  intro row
  have addr : address R α ξ q (kappaVal R i) < nuVal R α ξ + kappaVal R α*(q+1) := by
    rw [address,mul_add_one,add_assoc]
    exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 ik)
  have cut := (laws hR).between row ((add_le_add_iff_left _).2 zero_le) (addr.le.trans hy)
  have H := (grid_row1_same_cell hR aA ep ξμ qp qa ik (room _ ik)).1 cut
  rw [kIndex_kappaVal hR (ia.trans aA)] at H
  exact (lt_add_one d).not_ge ((add_le_add_iff_left (α*q)).1
    ((relative_cell_classifier lim (qa.trans_eq ep.symm) qp d j E).2.2 H))

end LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold
