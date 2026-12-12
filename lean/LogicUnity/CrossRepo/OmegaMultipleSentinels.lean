import LogicUnity.CrossRepo.OriginalOmegaTimesTwo

/-! Exact outgoing sentinels for a^(ω*k) with positive finite k.
The sentinel cap forces an ordinal multiple in the outer exponent;
a strictly ordered preceding marker forces the next multiple. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaMultiplePower (a : O) (k : ℕ) : O := a^(ω*(k:O))

theorem omegaMultiplePower_as_pure {a : O} (ea : (ω:O)^a=a) (k : ℕ) :
    omegaMultiplePower a k=(ω:O)^((ω:O)^(a+1)*k) := by
  rw [omegaMultiplePower,←epsilon_mul_omega_as_power ea,mul_assoc]
  exact ((opow_mul (ω:O) a (ω*(k:O))).trans
    (congrArg (fun x=>x^(ω*(k:O))) ea)).symm

theorem omegaMultiplePower_lt_epsilon {a e : O} (ea : (ω:O)^a=a) (ee : (ω:O)^e=e)
    (ae : a<e) (k : ℕ) : omegaMultiplePower a k<e := by
  have step : a+1<e := by
    rw [←Order.succ_eq_add_one]
    exact (epsilon_is_limit ee).isSuccPrelimit.succ_lt ae
  have D : (ω:O)^(a+1)<e := ((isNormal_opow one_lt_omega0).strictMono step).trans_eq ee
  have P : IsPrincipal (·+·) e := ee ▸ isPrincipal_add_omega0_opow _
  have exp : ∀ k : ℕ, (ω:O)^(a+1)*k<e := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero,mul_zero] using epsilon_pos ee
    | succ n ih => simpa only [Nat.cast_succ,mul_add,mul_one] using P ih D
  rw [omegaMultiplePower_as_pure ea]
  exact ((isNormal_opow one_lt_omega0).strictMono (exp k)).trans_eq ee

theorem omegaMultiplePower_gt_source {a : O} (ea : (ω:O)^a=a) {k : ℕ} (kp : 0<k) :
    a<omegaMultiplePower a k := by
  have mon : ω≤(ω:O)*(k:O) := by
    simpa only [mul_one] using mul_le_mul_right
      (show (1:O)≤(k:O) by exact_mod_cast kp) (ω:O)
  exact (epsilon_lt_omega_power ea).trans_le
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).monotone mon)

theorem omegaMultiplePower_exact_row (hR : presents (·≤1) true R)
    {a b : O} (ea : (ω:O)^a=a) {k : ℕ} (kp : 0<k) :
    R 1 (omegaMultiplePower a k) b ↔
      omegaMultiplePower a k≤b ∧ b≤omegaMultiplePower a k+(a+1) := by
  have ne : (ω:O)^(omegaMultiplePower a k)≠omegaMultiplePower a k := fun h=>
    (lt_irrefl _) (omegaMultiplePower_lt_epsilon ea h (omegaMultiplePower_gt_source ea kp) k)
  have pos : 0<(ω:O)^(a+1)*k := mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast kp)
  have cap : nonEpsilonCap (omegaMultiplePower a k)=omegaMultiplePower a k+(a+1) := by
    rw [omegaMultiplePower_as_pure ea,nonEpsilonCap_of_power pos,
      trailingPower_of_pure_term (a+1) (n:=k) kp]
  rw [rowOne_iff_nonEpsilonCap hR ne,cap]

/-- Above the kth marker, the same outgoing cap forces the next
exponent multiple; a copied marker is not assumed to be a power. -/
theorem omegaMultiplePower_sentinel_step (hR : presents (·≤1) true R)
    {a b : O} (ea : (ω:O)^a=a) {k : ℕ} (kp : 0<k)
    (above : omegaMultiplePower a k<b) (edge : R 1 b (b+(a+1))) :
    omegaMultiplePower a (k+1)≤b := by
  by_cases eb : (ω:O)^b=b
  · exact (omegaMultiplePower_lt_epsilon ea eb ((omegaMultiplePower_gt_source ea kp).trans above) _).le
  · have cap := ((rowOne_iff_nonEpsilonCap hR eb).mp edge).2
    by_cases form : ∃ x : O, 0<x ∧ b=(ω:O)^x
    · obtain ⟨x,xp,eq⟩ := form
      rw [eq,nonEpsilonCap_of_power xp] at cap
      have small : a+1≤trailingPower x :=
        (isNormal_add_right ((ω:O)^x)).strictMono.le_iff_le.mp cap
      obtain ⟨j,J⟩ := (powOmega_dvd_trailingPower_iff xp (a+1)).mpr small
      have gt : (ω:O)^(a+1)*(k:O)<x := by
        rw [omegaMultiplePower_as_pure ea,eq] at above
        exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp above
      have kj : (k:O)<j := (isNormal_mul_right (opow_pos _ omega0_pos)).strictMono.lt_iff_lt.mp (J ▸ gt)
      have next : ((k+1:ℕ):O)≤j := by
        rw [Nat.cast_succ,←Order.succ_eq_add_one]
        exact Order.succ_le_of_lt kj
      rw [omegaMultiplePower_as_pure ea,eq,J]
      exact opow_le_opow_right omega0_pos (mul_le_mul_right next _)
    · have no : nonEpsilonCap b=b := by simp [nonEpsilonCap,form]
      rw [no] at cap
      exact ((lt_add_of_pos_right b (zero_lt_one.trans_le le_add_self)).not_ge cap).elim

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omegaMultiplePower_exact_row
#print axioms LogicUnity.CrossRepo.omegaMultiplePower_sentinel_step
