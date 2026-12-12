import LogicUnity.CrossRepo.OriginalDoubleOmegaBoundary

/-! Old ordinal coefficients of the omega-power: exact caps, uniform
hereditary syntax, and finite protected multiplier witnesses. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem omegaExponent_lower {a : O} (ea : (ω : O)^a=a) : a≤a*ω := by
  simpa only [mul_one] using (isNormal_mul_right (epsilon_pos ea)).monotone one_lt_omega0.le

theorem omegaExponent_inside (hR : presents (·≤1) true R) {a : O} (ea : (ω : O)^a=a) :
    a*ω<nextEpsLevel hR a 0 := by
  obtain ⟨E,lt⟩ := (nextEpsLevel_isLeast hR a 0).1
  have step : a+1<nextEpsLevel hR a 0 := by
    rw [←Order.succ_eq_add_one]
    exact (epsilon_is_limit E).isSuccPrelimit.succ_lt lt
  rw [epsilon_mul_omega_as_power ea]
  exact ((isNormal_opow one_lt_omega0).strictMono step).trans_eq E

theorem omegaPower_mul_inside (hR : presents (·≤1) true R) {a c : O}
    (ea : (ω : O)^a=a) (ca : c≤a) :
    a^ω*c<nextEpsLevel hR a 0 := by
  obtain ⟨E,lt⟩ := (nextEpsLevel_isLeast hR a 0).1
  have P : IsPrincipal (·+·) (nextEpsLevel hR a 0) := E ▸ isPrincipal_add_omega0_opow _
  have step := P (omegaExponent_inside hR ea) lt
  have upper : a^ω*a=(ω : O)^(a*ω+a) := by rw [opow_add,←epsilon_omega_power_as_power ea,ea]
  exact (mul_le_mul_right ca _).trans_lt
    (upper ▸ ((isNormal_opow one_lt_omega0).strictMono step).trans_eq E)

theorem omega_coefficient_actual_cap {a c : O} (ea : (ω : O)^a=a)
    (hc : 1<c) (ca : c<a) :
    nonEpsilonCap (a^ω*c)=a^ω*c+scaleTail c := by
  rw [epsilon_omega_power_as_power ea]
  exact pure_coefficient_actual_cap ea hc ca (omegaExponent_lower ea) ⟨ω,rfl⟩

theorem omega_coefficient_buffer_iff (hR : presents (·≤1) true R)
    {a c : O} (ea : (ω : O)^a=a) (hc : 1<c) (ca : c<a) :
    R 1 a (a^ω*c+scaleTail c) ↔ R 1 a (a^ω*c) := by
  have base : a^ω≤a^ω*c := by
    simpa only [mul_one] using mul_le_mul_right hc.le (a^ω)
  have lt := (epsilon_lt_omega_power ea).trans_le base
  refine ⟨fun h=>rowOne_between hR le_rfl lt.le le_self_add h,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have no : (ω : O)^(a^ω*c)≠a^ω*c := fun eq =>
    (omegaPower_mul_inside hR ea ca.le).not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨eq,lt⟩)
  rw [rowOne_iff_nonEpsilonCap hR no,omega_coefficient_actual_cap ea hc ca]
  exact ⟨le_self_add,le_rfl⟩

private def omegaCoefficientExponent (e : O) : BandTerm :=
  .node (.node .root 1 (.old 1)) 1 (.old e)

private theorem omega_coefficient_exponent {a e : O} (ea : (ω : O)^a=a) (eA : e<a) :
    (omegaCoefficientExponent e).Valid a ∧ a≤(omegaCoefficientExponent e).val a ∧
    (ω : O)^((omegaCoefficientExponent e).val a)=a^ω*ω^e := by
  let s := BandTerm.node .root 1 (.old 1)
  have a1 := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have sv : s.val a=a+1 := by simp [s,BandTerm.val,ea]
  have sV : s.Valid a := by
    change True ∧ (1:O)<a ∧ a≤a ∧ 0<1 ∧ 1<ω^a ∧ a<s.val a
    rw [ea,sv]
    exact ⟨trivial,a1,le_rfl,by decide,a1,lt_add_one _⟩
  have ex : (ω : O)^(s.val a)=a*ω := by rw [sv,←epsilon_mul_omega_as_power ea]
  have large : a<a*ω := by
    simpa only [mul_one] using (isNormal_mul_right (epsilon_pos ea)).strictMono one_lt_omega0
  have val : (omegaCoefficientExponent e).val a=a*ω+e := by
    change ω^(s.val a)*((1:ℕ):O)+e=a*ω+e
    simp only [Nat.cast_one,mul_one,ex]
  refine ⟨⟨sV,eA,by change a≤s.val a; rw [sv]; exact le_self_add,by decide,?_ ,?_⟩, ?_,?_⟩
  · exact eA.trans (ex.symm ▸ large)
  · change a<(omegaCoefficientExponent e).val a; rw [val]; exact large.trans_le le_self_add
  · rw [val]; exact large.le.trans le_self_add
  · rw [val,opow_add,epsilon_omega_power_as_power ea]

theorem omega_coefficient_term (floor : O) (V : O→O→O)
    (small : ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a → V a r<a^ω)
    (lower : ∃ U : O→BandTerm, ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O, 0<c →
      ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧
        ∀ {a r : O}, (ω : O)^a=a → c<a → floor<a → r<a →
          (T r).Valid a ∧ (T r).val a=a^ω*c+V a r :=
  coefficient_term_schema (fun a=>a^ω) omegaCoefficientExponent omega_coefficient_exponent
    epsilon_lt_omega_power floor V small lower

/-- Finite relative forcing above the copied omega-power, whose image
need only be bounded from below by the omega-power of the copied root. -/
theorem finite_omega_coefficient_trace (hR : presents (·≤1) true R)
    {a c : O} (ea : (ω : O)^a=a) (cp : 0<c) (ca : c<a) :
    ∃ S : Finset O, a^ω*c∈S ∧
      (∀ x∈S,x≤a^ω*c+scaleTail c) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω : O)^f a=f a → c<f a → (f a)^ω≤f (a^ω) → (f a)^ω*c≤f (a^ω*c) := by
  obtain ⟨S,_,_,cx,cap,_,force⟩ := finite_protected_pure_scale_trace hR ea
    (omegaExponent_lower ea) (omegaExponent_inside hR ea) c cp ca
  rw [←epsilon_omega_power_as_power ea] at cx cap force
  exact ⟨S,cx,cap,fun f cf kf ef cfa lo=>by
    simpa only [←epsilon_omega_power_as_power ef] using
      force f cf kf ef cfa (f a*ω) (omegaExponent_lower ef) (omegaExponent_inside hR ef)
        (by simpa only [←epsilon_omega_power_as_power ef] using lo)⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omega_coefficient_buffer_iff
#print axioms LogicUnity.CrossRepo.omega_coefficient_term
#print axioms LogicUnity.CrossRepo.finite_omega_coefficient_trace
