import LogicUnity.CrossRepo.DotAnswerCoreWallEnvelope
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking

/-! The first native limit tag inside a ν interval. Successor multiples
cannot reach their own next point; the first limit multiple does.
This extracts order information beyond finite cardinality from a
downward row-two covering. -/
namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnKappaRecursion RnCarlsonRow2Recurrence RnRowKComponents
open RnCarlsonWilkenTracking (pureR2_rowOne_succ_iff not_rowOne_of_isolated_rowTwo_target)
open RnSerialCalibration (rows_le rows2_rows1)
open RnGeneralCoreHierarchy (strict_higher_incoming_rowM)

theorem on_grid {κ a b : O} (k : 0<κ) (da : κ∣a) (db : κ∣b) (le : a≤b) :
    ∃ q : O, b=a+κ*q := by
  obtain ⟨x,rfl⟩ := da
  obtain ⟨y,rfl⟩ := db
  have hxy : x≤y := (mul_le_mul_iff_right₀ k).mp le
  exact ⟨y-x,by rw [←mul_add,Ordinal.add_sub_cancel_of_le hxy]⟩

theorem grid_mono {κ : O} (p : 0<κ) (ν : O) : StrictMono (fun q : O=>ν+κ*q) :=
  (Ordinal.isNormal_add_right ν).strictMono.comp (Ordinal.isNormal_mul_right p).strictMono

theorem native_kappa_gt_one {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (ha : α<A) (he : (ω:O)^α=α) : 1<kappaVal rows α := by
  rw [←kappaVal_one hR]
  exact kappaVal_strictMono hR (admissible_epsilon he).1 ha

theorem successor_grid_no_row1 {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (ha : α<A) (he : (ω:O)^α=α) (hξ : ξ≤muVal rows α) (q : O)
    (h : nuVal rows α ξ+kappaVal rows α*(q+1) ∈ blockJ rows α ξ) :
    ∀ y, nuVal rows α ξ+kappaVal rows α*(q+1)<y →
      ¬ rows 1 (nuVal rows α ξ+kappaVal rows α*(q+1)) y := by
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  let k := kappaVal rows α
  let v := nuVal rows α ξ
  let l := v+k*q
  let w := v+k*(q+1)
  have kp := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 ha ai hξ).2.1
  have ld : k∣l := dvd_add vd (dvd_mul_right _ _)
  have wd : k∣w := dvd_add vd (dvd_mul_right _ _)
  have lw : l<w := grid_mono kp _ (lt_add_one q)
  have vw : v<w := (show v≤l from le_self_add).trans_lt lw
  have r := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 ha ai hξ).mpr ⟨h,wd⟩
  refine not_rowOne_of_isolated_rowTwo_target hR vw r lw ?_
  intro x lx xw rx
  have xd : k∣x := dvd_of_rowTwo_dvd hR a1 ha ai vd rx
  have step := dvd_step kp ld xd lx
  have eq : l+k=w := by simp [l,w,mul_add_one,add_assoc]
  change x < w at xw
  exact xw.not_ge (eq ▸ step)

theorem first_limit_grid_tag {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (ha : α<A) (he : (ω:O)^α=α) (hξ : ξ≤muVal rows α)
    (h : nuVal rows α ξ+kappaVal rows α*ω ∈ blockJ rows α ξ) :
    rows 1 (nuVal rows α ξ+kappaVal rows α*ω) (nuVal rows α ξ+kappaVal rows α*ω+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  let k := kappaVal rows α
  let v := nuVal rows α ξ
  let w := v+k*ω
  have kp := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 ha ai hξ).2.1
  have wd : k∣w := dvd_add vd (dvd_mul_right _ _)
  have un := (Ordinal.isNormal_add_right v).comp (Ordinal.isNormal_mul_right kp)
  have co : ∀ z<w, ∃ q<ω, z<v+k*q := fun z hz =>
    (un.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hz
  have vw : v<w := lt_add_of_pos_right _ (mul_pos kp Ordinal.omega0_pos)
  have r : rows 2 v w := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 ha ai hξ).mpr ⟨h,wd⟩
  have vroot : rootK rows 2 v=v := (rootK_eq_self_iff hR (by decide) (by decide) _).mpr
    (nuVal_mem_nuSet hR a1 ha ai hξ).2.2
  have wr : rootK rows 2 w=v := (rootK_eq_of_rowK hR (k:=2) (by decide)
      (fun j _ hj=>hj) r).symm.trans vroot
  have lim : Order.IsSuccLimit w :=
    Ordinal.isSuccLimit_iff.mpr ⟨(zero_le.trans_lt vw).ne',Order.isSuccPrelimit_of_succ_lt (by
      intro z zw
      obtain ⟨q,qw,zq⟩ := co z zw
      exact (Order.succ_le_of_lt zq).trans_lt (grid_mono kp v qw))⟩
  apply (pureR2_rowOne_succ_iff hR w).mpr
  refine ⟨lim,?_⟩
  intro x xw x2 z zw
  have vx : v≤x := wr ▸ rootK_le _ x2
  have xv : x=v := by
    by_contra n
    have lx := lt_of_le_of_ne vx (Ne.symm n)
    have xd : k∣x := dvd_of_rowOne_dvd hR a1 ha ai wd (rows2_rows1 hR x2)
    obtain ⟨q,xq⟩ := on_grid kp vd xd vx
    have q0 : 0<q := by
      apply pos_iff_ne_zero.mpr
      intro e
      rw [e,mul_zero,add_zero] at xq
      exact n xq
    have qw : q<ω := (grid_mono kp v).lt_iff_lt.mp (xq ▸ xw)
    obtain ⟨i,rfl⟩ := Ordinal.lt_omega0.mp qw
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := by
      have ip : 0 < i := by exact_mod_cast q0
      exact ⟨i-1,by omega⟩
    have e : x=v+k*((j:O)+1) := by simpa only [Nat.cast_succ] using xq
    have xj : x∈blockJ rows α ξ := ⟨vx,xw.le.trans h.2⟩
    have b := successor_grid_no_row1 hR ha he hξ j (e ▸ xj) w (e ▸ xw)
    exact b (e ▸ rows2_rows1 hR x2)
  obtain ⟨q,qw,zq⟩ := co z zw
  let y := v+k*q
  have yw : y<w := grid_mono kp v qw
  refine ⟨y,zq,yw,?_⟩
  rw [xv]
  exact (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 ha ai hξ).mpr
    ⟨⟨le_self_add,yw.le.trans h.2⟩,dvd_add vd (dvd_mul_right _ _)⟩

#print axioms successor_grid_no_row1
#print axioms first_limit_grid_tag
end LogicUnity.CrossRepo.DotAnswerCoreWall
