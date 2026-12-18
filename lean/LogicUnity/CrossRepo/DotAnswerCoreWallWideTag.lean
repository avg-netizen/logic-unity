import LogicUnity.CrossRepo.DotAnswerCoreWallNativeClip

namespace LogicUnity.CrossRepo.DotAnswerCoreWall
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRow2Recurrence RnRowKComponents
open RnCarlsonWilkenTracking (pureR2_rowOne_succ_iff)
open RnSerialCalibration (rows2_rows1)
open RnGeneralCoreHierarchy (strict_higher_incoming_rowM)
open RnCarlsonRecurrence (isSuccLimit_omega0_opow)

theorem native_no_grid_cross {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (ha : α<A) (he : (ω:O)^α=α) (hξ : ξ≤muVal rows α)
    {q r : O} (qp : 0<q) (qa : q<α) (qr : q<r)
    (qJ : nuVal rows α ξ+kappaVal rows α*q∈blockJ rows α ξ) :
    ¬rows 1 (nuVal rows α ξ+kappaVal rows α*q)
      (nuVal rows α ξ+kappaVal rows α*r) := by
  intro h
  let k := kappaVal rows α
  let v := nuVal rows α ξ
  let w := v+k*q
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  have g : lhVal q + 1 ≤ k := Order.add_one_le_of_lt (lhVal_lt_kappaVal_of_lt hR qa ha)
  have mid : w+lhVal q+1≤v+k*r := by
    calc w+lhVal q+1 = w+(lhVal q+1) := add_assoc ..
      _ ≤ w+k := (add_le_add_iff_left _).mpr g
      _ = v+k*(q+1) := by rw [mul_add_one,←add_assoc]
      _ ≤ v+k*r := (grid_mono kp v).monotone (Order.add_one_le_of_lt qr)
  exact native_clip_small_coefficient hR ha he hξ q qa qp qJ
    ((laws hR).between h (le_self_add.trans le_self_add) mid)

theorem native_no_inner_row2_through_alpha {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (ha : α<A) (he : (ω:O)^α=α) (hξ : ξ≤muVal rows α)
    {q b : O} (qp : 0<q) (qa : q≤α)
    (qJ : nuVal rows α ξ+kappaVal rows α*q∈blockJ rows α ξ)
    (hb : nuVal rows α ξ+kappaVal rows α*q<b) :
    ¬rows 2 (nuVal rows α ξ+kappaVal rows α*q) b := by
  intro h
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  let k := kappaVal rows α
  let v := nuVal rows α ξ
  let w := v+k*q
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 ha ai hξ).2.1
  have wd : k∣w := dvd_add vd (dvd_mul_right _ _)
  have vw : v<w := lt_add_of_pos_right _ (mul_pos kp qp)
  obtain ⟨u,uw,vu,ur⟩ := strict_higher_incoming_rowM hR 1 le_rfl
    (fun _ _ j => j.trans (by decide)) (by decide : 1+1≤2) (by decide : 2≤2) hb h v vw
  have ud : k∣u := dvd_of_rowOne_dvd hR a1 ha ai wd ur
  obtain ⟨j,e⟩ := on_grid kp vd ud vu.le
  have jp : 0<j := pos_iff_ne_zero.mpr fun no => by
    rw [no,mul_zero,add_zero] at e
    exact vu.ne' e
  have jq : j<q := (grid_mono kp v).lt_iff_lt.mp (e ▸ uw)
  have uj : u∈blockJ rows α ξ := ⟨vu.le,uw.le.trans qJ.2⟩
  exact native_no_grid_cross hR ha he hξ jp (jq.trans_le qa) jq (e ▸ uj) (e ▸ ur)

theorem exact_grid_limit_tag_through_alpha {rows : Rows}
    (hR : presents (·≤2) false rows) {α ξ : O} (ha : α<A) (he : (ω:O)^α=α)
    (hξ : ξ≤muVal rows α) {q : O} (qp : 0<q) (qa : q≤α)
    (qJ : nuVal rows α ξ+kappaVal rows α*q∈blockJ rows α ξ) :
    rows 1 (nuVal rows α ξ+kappaVal rows α*q) (nuVal rows α ξ+kappaVal rows α*q+1) ↔
      Order.IsSuccLimit q := by
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  let k := kappaVal rows α
  let v := nuVal rows α ξ
  let w := v+k*q
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 ha ai hξ).2.1
  have wd : k∣w := dvd_add vd (dvd_mul_right _ _)
  have vw : v<w := lt_add_of_pos_right _ (mul_pos kp qp)
  have vr := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 ha ai hξ).mpr ⟨qJ,wd⟩
  constructor
  · intro tg
    by_contra h
    obtain ⟨p,e⟩ : ∃ p : O,q=p+1 := by
      induction q using Ordinal.limitRecOn with
      | zero => exact (lt_irrefl _ qp).elim
      | add_one p _ => exact ⟨p,rfl⟩
      | limit p hl _ => exact (h hl).elim
    subst q
    exact successor_grid_no_row1 hR ha he hξ p qJ _ (lt_add_one _) tg
  · intro lim
    have norm := (Ordinal.isNormal_add_right v).comp (Ordinal.isNormal_mul_right kp)
    have co : ∀ x<w, ∃ p<q, x<v+k*p := fun _ xl =>
      (norm.lt_iff_exists_lt lim).mp xl
    have wlim : Order.IsSuccLimit w :=
      Ordinal.isSuccLimit_iff.mpr ⟨(zero_le.trans_lt vw).ne',Order.isSuccPrelimit_of_succ_lt (by
        intro z zw
        obtain ⟨p,pq,zp⟩ := co z zw
        exact (Order.succ_le_of_lt zp).trans_lt (grid_mono kp v pq))⟩
    apply (pureR2_rowOne_succ_iff hR w).mpr
    refine ⟨wlim,?_⟩
    intro x xw x2 z zw
    have rt : rootK rows 2 v=v :=
      (rootK_eq_self_iff hR (by decide) (by decide) _).mpr
        (nuVal_mem_nuSet hR a1 ha ai hξ).2.2
    have rw : rootK rows 2 w=v :=
      (rootK_eq_of_rowK hR (k:=2) (by decide) (fun j _ hj=>hj) vr).symm.trans rt
    have vx : v≤x := rw ▸ rootK_le _ x2
    have xv : x=v := by
      by_contra no
      have vx' := lt_of_le_of_ne vx (Ne.symm no)
      have xd : k∣x := dvd_of_rowOne_dvd hR a1 ha ai wd (rows2_rows1 hR x2)
      obtain ⟨p,e⟩ := on_grid kp vd xd vx
      have qp' : 0<p := pos_iff_ne_zero.mpr fun h => by
        rw [h,mul_zero,add_zero] at e; exact no e
      have pq : p<q := (grid_mono kp v).lt_iff_lt.mp (e ▸ xw)
      have xJ : x∈blockJ rows α ξ := ⟨vx,xw.le.trans qJ.2⟩
      exact native_no_grid_cross hR ha he hξ qp' (pq.trans_le qa) pq (e ▸ xJ)
        (e ▸ rows2_rows1 hR x2)
    obtain ⟨p,pq,zp⟩ := co z zw
    let t := v+k*p
    have tw : t<w := grid_mono kp v pq
    refine ⟨t,zp,tw,?_⟩
    rw [xv]
    exact (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 ha ai hξ).mpr
      ⟨⟨le_self_add,tw.le.trans qJ.2⟩,dvd_add vd (dvd_mul_right _ _)⟩

#print axioms native_no_grid_cross
#print axioms native_no_inner_row2_through_alpha
#print axioms exact_grid_limit_tag_through_alpha
end LogicUnity.CrossRepo.DotAnswerCoreWall
