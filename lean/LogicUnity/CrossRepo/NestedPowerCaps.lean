import LogicUnity.CrossRepo.OriginalAllTwoPartner

/-! The exact buffer at a proper ordinal coefficient of any finite
nested power, with the original reachable row and no extrapolation
from the square/cube cases. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def nestedExponent (a : O) (d : ℕ) : O := a*((d+2:ℕ):O)

theorem nestedPower_as_pure {a : O} (ea : (ω : O)^a=a) (d : ℕ) :
    (ω : O)^(nestedExponent a d)=nestedPower a d := by rw [nestedExponent,opow_mul,ea,nestedPower]

theorem nestedExponent_lower {a : O} (d : ℕ) : a ≤ nestedExponent a d := by
  simpa only [nestedExponent,mul_one] using mul_le_mul_right
    (show (1:O)≤((d+2:ℕ):O) by exact_mod_cast (show 1≤d+2 by omega)) a

theorem finite_mul_inside_next (hR : presents (· ≤ 1) true R) (a : O) (n : ℕ) :
    a*(n:O) < nextEpsLevel hR a 0 := by
  have nxt := (nextEpsLevel_isLeast hR a 0).1
  have principal : IsPrincipal (· + ·) (nextEpsLevel hR a 0) := nxt.1 ▸ isPrincipal_add_omega0_opow _
  induction n with
  | zero => simpa only [Nat.cast_zero,mul_zero] using zero_le.trans_lt nxt.2
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one]; exact principal ih nxt.2

theorem nestedExponent_inside (hR : presents (· ≤ 1) true R) (a : O) (d : ℕ) :
    nestedExponent a d < nextEpsLevel hR a 0 := finite_mul_inside_next hR a (d+2)

theorem nestedPower_step (a : O) (d : ℕ) :
    nestedPower a d*a=nestedPower a (d+1) := by
  simp only [nestedPower,show d+1+2=d+2+1 by omega,Nat.cast_add,Nat.cast_one,opow_add_one]

theorem nested_power_mul_inside (hR : presents (· ≤ 1) true R) {a c : O}
    (ea : (ω : O)^a=a) (ca : c≤a) (d : ℕ) :
    nestedPower a d*c < nextEpsLevel hR a 0 := by
  have nxt := (nextEpsLevel_isLeast hR a 0).1
  have step := (mul_le_mul_right ca (nestedPower a d)).trans_eq (nestedPower_step a d)
  have inside := (isNormal_opow one_lt_omega0).strictMono (nestedExponent_inside hR a (d+1))
  rw [nestedPower_as_pure ea,nxt.1] at inside
  exact step.trans_lt inside

private theorem trailing_short_after_exponent {a e k : O} (ea : (ω : O)^a=a)
    (ep : 0<e) (eA : e<a) (ak : a≤k) (dv : a∣k) :
    trailingPower (k+e)=trailingPower e := by
  have pos' : (0:O)<k+e := (epsilon_pos ea).trans_le (ak.trans le_self_add)
  let t := trailingPower e
  have tA : t<a := (trailingPower_le ep).trans_lt eA
  have tS : Order.succ t<a := (epsilon_is_limit ea).isSuccPrelimit.succ_lt tA
  have divides (r : O) (ra : r≤a) : (ω : O)^r ∣ k :=
    (power_dvd_power ra).trans (show (ω : O)^a ∣ k by rw [ea]; exact dv)
  apply le_antisymm
  · by_contra! notle
    have h := (powOmega_dvd_trailingPower_iff pos' (Order.succ t)).mpr (Order.succ_le_of_lt notle)
    have he := (Ordinal.dvd_add_iff (divides _ tS.le)).mp h
    exact (Order.lt_succ t).not_ge ((powOmega_dvd_trailingPower_iff ep _).mp he)
  · exact (powOmega_dvd_trailingPower_iff pos' _).mp
      ((Ordinal.dvd_add_iff (divides t tA.le)).mpr ((powOmega_dvd_trailingPower_iff ep _).mpr le_rfl))

private theorem pure_mul_iff {k c : O} (kp : 0<k) (cp : 0<c) :
    (∃ p : O, 0<p ∧ (ω : O)^k*c=(ω : O)^p) ↔ c=(ω : O)^log ω c := by
  let B := (ω : O)^k
  have N := isNormal_mul_right (opow_pos k omega0_pos)
  constructor
  · rintro ⟨p,_,prod⟩
    have sq : B ≤ B*c := by
      simpa only [mul_one] using N.monotone (Order.one_le_iff_pos.mpr cp)
    have lp : k ≤ p := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.mp (sq.trans_eq prod)
    have E : B*c=B*ω^(p-k) := by
      change (ω : O)^k*c=ω^k*ω^(p-k)
      rw [prod,←opow_add,Ordinal.add_sub_cancel_of_le lp]
    have power := N.strictMono.injective E
    rw [power,log_opow one_lt_omega0]
  · intro cnf
    refine ⟨k+log ω c,kp.trans_le le_self_add,?_⟩
    rw [opow_add]
    exact congrArg (B*·) cnf

/-- The exact outgoing cap of an old coefficient greater than one,
above any pure-power start whose exponent is an epsilon multiple. -/
theorem pure_coefficient_actual_cap {a c k : O} (ea : (ω : O)^a=a)
    (hc : 1<c) (ca : c<a) (ak : a≤k) (dv : a∣k) :
    nonEpsilonCap ((ω : O)^k*c)=(ω : O)^k*c+scaleTail c := by
  let b := (ω : O)^k
  have kp := (epsilon_pos ea).trans_le ak
  have cp := zero_lt_one.trans hc
  by_cases h : c=(ω : O)^log ω c
  · let e := log ω c
    have ep : 0<e := by
      by_contra! hn
      have ez : e=0 := le_antisymm hn zero_le
      have c1 : c=1 := h.trans (by change ω^e=1; rw [ez,opow_zero])
      exact hc.ne' c1
    have form : b*c=(ω : O)^(k+e) := by
      rw [opow_add]
      exact congrArg (b*·) h
    have gp := kp.trans_le (le_self_add : k≤k+e)
    have cap := trailing_short_after_exponent ea ep ((log_le_self _ _).trans_lt ca) ak dv
    change nonEpsilonCap (b*c)=b*c+scaleTail c
    simp only [scaleTail,if_pos (show c=(ω : O)^e from h),powerTail,show log ω c=e from rfl,if_neg ep.ne']
    rw [form,nonEpsilonCap_of_power gp,cap]
  · have hn : ¬∃ p : O, 0<p ∧ b*c=(ω : O)^p := fun ex=> h ((pure_mul_iff kp cp).mp ex)
    change nonEpsilonCap (b*c)=b*c+scaleTail c
    simp [nonEpsilonCap,hn,scaleTail,h]

theorem nested_coefficient_actual_cap {a c : O} (ea : (ω : O)^a=a)
    (hc : 1<c) (ca : c<a) (d : ℕ) :
    nonEpsilonCap (nestedPower a d*c)=nestedPower a d*c+scaleTail c := by
  rw [←nestedPower_as_pure ea]
  exact pure_coefficient_actual_cap ea hc ca (nestedExponent_lower d) ⟨_,rfl⟩

theorem nested_grown_coeff_lower {a c : O} (ea : (ω : O)^a=a) (hc : 1<c) (d : ℕ) :
    nestedPower a d+a ≤ nestedPower a d*c := by
  have h2 : (1:O)+1 ≤ c := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt hc
  calc nestedPower a d+a ≤ nestedPower a d+nestedPower a d :=
      add_le_add_right (epsilon_lt_nestedPower ea d).le _
    _ = nestedPower a d*(1+1) := by rw [mul_add,mul_one]
    _ ≤ nestedPower a d*c := mul_le_mul_right h2 _

theorem nested_coeff_buffer_iff (hR : presents (· ≤ 1) true R)
    {a c : O} (ea : (ω : O)^a=a) (hc : 1<c) (ca:c<a) (d : ℕ) :
    R 1 a (nestedPower a d*c+scaleTail c) ↔ R 1 a (nestedPower a d*c) := by
  have lt : a<nestedPower a d*c := (epsilon_lt_nestedPower ea d).trans_le
    (le_self_add.trans (nested_grown_coeff_lower ea hc d))
  refine ⟨fun h=>rowOne_between hR le_rfl lt.le le_self_add h,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have no : (ω : O)^(nestedPower a d*c) ≠ nestedPower a d*c := fun h=>
    (nested_power_mul_inside hR ea ca.le d).not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨h,lt⟩)
  rw [rowOne_iff_nonEpsilonCap hR no,nested_coefficient_actual_cap ea hc ca]
  exact ⟨le_self_add,le_rfl⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.nested_coefficient_actual_cap
#print axioms LogicUnity.CrossRepo.nested_coeff_buffer_iff
