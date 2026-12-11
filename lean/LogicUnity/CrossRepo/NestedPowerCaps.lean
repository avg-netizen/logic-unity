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

private theorem trailing_short_after_exponent {a e : O} (ea : (ω : O)^a=a)
    (ep : 0<e) (eA : e<a) (d : ℕ) :
    trailingPower (nestedExponent a d+e)=trailingPower e := by
  have pos' : (0:O)<nestedExponent a d+e :=
    (epsilon_pos ea).trans_le ((nestedExponent_lower d).trans le_self_add)
  let t := trailingPower e
  have tA : t<a := (trailingPower_le ep).trans_lt eA
  have tS : Order.succ t<a := (epsilon_is_limit ea).isSuccPrelimit.succ_lt tA
  have divides (r : O) (ra : r≤a) : (ω : O)^r ∣ nestedExponent a d := by
    obtain ⟨q,hq⟩ := (power_dvd_power ra).trans (show (ω:O)^a∣a from ⟨1,by simpa using ea.symm⟩)
    exact ⟨q*((d+2:ℕ):O),by rw [nestedExponent,←mul_assoc,←hq]⟩
  apply le_antisymm
  · by_contra! notle
    have h := (powOmega_dvd_trailingPower_iff pos' (Order.succ t)).mpr (Order.succ_le_of_lt notle)
    have he := (Ordinal.dvd_add_iff (divides _ tS.le)).mp h
    exact (Order.lt_succ t).not_ge ((powOmega_dvd_trailingPower_iff ep _).mp he)
  · exact (powOmega_dvd_trailingPower_iff pos' _).mp
      ((Ordinal.dvd_add_iff (divides t tA.le)).mpr ((powOmega_dvd_trailingPower_iff ep _).mpr le_rfl))

private theorem pure_nested_mul_iff {a c : O} (ea : (ω : O)^a=a) (cp : 0<c) (d : ℕ) :
    (∃ p : O, 0<p ∧ nestedPower a d*c=(ω : O)^p) ↔ c=(ω : O)^log ω c := by
  have ap := epsilon_pos ea
  have N := isNormal_mul_right (show 0<nestedPower a d from opow_pos _ ap)
  constructor
  · rintro ⟨p,_,prod⟩
    have sq : nestedPower a d ≤ nestedPower a d*c := by
      simpa only [mul_one] using N.monotone (Order.one_le_iff_pos.mpr cp)
    have lp : nestedExponent a d ≤ p := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.mp
      ((nestedPower_as_pure ea d).trans_le (sq.trans_eq prod))
    have E : nestedPower a d*c=nestedPower a d*ω^(p-nestedExponent a d) := by
      rw [prod,←nestedPower_as_pure ea,←opow_add,Ordinal.add_sub_cancel_of_le lp]
    have power := N.strictMono.injective E
    rw [power,log_opow one_lt_omega0]
  · intro cnf
    let p := nestedExponent a d+log ω c
    have pp : 0<p := ap.trans_le ((nestedExponent_lower d).trans le_self_add)
    refine ⟨p,pp,?_⟩
    change nestedPower a d*c=ω^(nestedExponent a d+log ω c)
    rw [opow_add,nestedPower_as_pure ea]
    exact congrArg (nestedPower a d*·) cnf

theorem nested_coefficient_actual_cap {a c : O} (ea : (ω : O)^a=a)
    (hc : 1<c) (ca : c<a) (d : ℕ) :
    nonEpsilonCap (nestedPower a d*c)=nestedPower a d*c+scaleTail c := by
  let b := nestedPower a d
  have ap := epsilon_pos ea
  have cp := zero_lt_one.trans hc
  by_cases h : c=(ω : O)^log ω c
  · let e := log ω c
    have ep : 0<e := by
      by_contra! hn
      have ez : e=0 := le_antisymm hn zero_le
      have c1 : c=1 := h.trans (by change ω^e=1; rw [ez,opow_zero])
      exact hc.ne' c1
    have form : b*c=(ω : O)^(nestedExponent a d+e) := by
      rw [opow_add,nestedPower_as_pure ea]
      exact congrArg (b*·) h
    have gp := ap.trans_le ((nestedExponent_lower d).trans (le_self_add : nestedExponent a d≤nestedExponent a d+e))
    have cap := trailing_short_after_exponent ea ep ((log_le_self _ _).trans_lt ca) d
    change nonEpsilonCap (b*c)=b*c+scaleTail c
    simp only [scaleTail,if_pos (show c=(ω : O)^e from h),powerTail,show log ω c=e from rfl,if_neg ep.ne']
    rw [form,nonEpsilonCap_of_power gp,cap]
  · have hn : ¬∃ p : O, 0<p ∧ b*c=(ω : O)^p := fun ex=> h ((pure_nested_mul_iff ea cp d).mp ex)
    change nonEpsilonCap (b*c)=b*c+scaleTail c
    simp [nonEpsilonCap,hn,scaleTail,h]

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
