import LogicUnity.CrossRepo.OmegaMultipleHigherOffsets

/-! A proper old leading coefficient on an omega-multiple base.
Both the hereditary term and the finite scale copy are explicit. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaMultipleExponent (a : O) (k : ℕ) : O := a*(ω*(k:O))

theorem omegaMultiplePower_pureExponent {a : O} (ea : (ω:O)^a=a) (k : ℕ) :
    omegaMultiplePower a k=(ω:O)^(omegaMultipleExponent a k) := by
  exact ((opow_mul (ω:O) a (ω*(k:O))).trans
    (congrArg (fun x=>x^(ω*(k:O))) ea)).symm

theorem omegaMultipleExponent_ge (a : O) {k : ℕ} (kp : 0<k) :
    a≤omegaMultipleExponent a k := by
  have m : (ω:O)≤ω*(k:O) := by
    simpa only [mul_one] using mul_le_mul_right (show (1:O)≤(k:O) by exact_mod_cast kp) (ω:O)
  have up := mul_le_mul_right (one_lt_omega0.le.trans m) a
  simpa only [omegaMultipleExponent,mul_one] using up

theorem omegaMultipleExponent_inside (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) (k : ℕ) :
    omegaMultipleExponent a k<nextEpsLevel hR a 0 := by
  let e := nextEpsLevel hR a 0
  have E : (ω:O)^e=e := (nextEpsLevel_isLeast hR a 0).1.1
  have ae : a<e := (nextEpsLevel_isLeast hR a 0).1.2
  have L := omegaMultiplePower_lt_epsilon ea E ae k
  rw [omegaMultiplePower_pureExponent ea,←E] at L
  exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp L

theorem omegaMultiple_mul_inside (hR : presents (·≤1) true R) {a c : O}
    (ea : (ω:O)^a=a) (ca : c≤a) (k : ℕ) : omegaMultiplePower a k*c<nextEpsLevel hR a 0 := by
  let e := nextEpsLevel hR a 0
  have E : (ω:O)^e=e := (nextEpsLevel_isLeast hR a 0).1.1
  have ae : a<e := (nextEpsLevel_isLeast hR a 0).1.2
  have P : IsPrincipal (·+·) e := E ▸ isPrincipal_add_omega0_opow _
  have L : omegaMultiplePower a k*a=(ω:O)^(omegaMultipleExponent a k+a) := by
    rw [opow_add,ea,omegaMultiplePower_pureExponent ea]
  exact (mul_le_mul_right ca _).trans_lt
    (L.symm ▸ (((isNormal_opow one_lt_omega0).strictMono
      (P (omegaMultipleExponent_inside hR ea k) ae)).trans_eq E))

theorem omegaMultiple_coefficient_cap {a c : O} (ea : (ω:O)^a=a)
    (hc : 1<c) (ca : c<a) {k : ℕ} (kp : 0<k) :
    nonEpsilonCap (omegaMultiplePower a k*c)=omegaMultiplePower a k*c+scaleTail c := by
  rw [omegaMultiplePower_pureExponent ea]
  exact pure_coefficient_actual_cap ea hc ca (omegaMultipleExponent_ge a kp) ⟨_,rfl⟩

theorem omegaMultiple_coefficient_buffer_iff (hR : presents (·≤1) true R) {a c : O}
    (ea : (ω:O)^a=a) (hc : 1<c) (ca : c<a) {k : ℕ} (kp : 0<k) :
    R 1 a (omegaMultiplePower a k*c+scaleTail c) ↔ R 1 a (omegaMultiplePower a k*c) := by
  have lb : omegaMultiplePower a k≤omegaMultiplePower a k*c := by
    simpa only [mul_one] using mul_le_mul_right hc.le (omegaMultiplePower a k)
  have above := (omegaMultiplePower_gt_source ea kp).trans_le lb
  refine ⟨fun h=>rowOne_between hR le_rfl above.le le_self_add h,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have no : (ω:O)^(omegaMultiplePower a k*c)≠omegaMultiplePower a k*c := fun eq=>
    (omegaMultiple_mul_inside hR ea ca.le k).not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨eq,above⟩)
  rw [rowOne_iff_nonEpsilonCap hR no,omegaMultiple_coefficient_cap ea hc ca kp]
  exact ⟨le_self_add,le_rfl⟩

private def omegaMultipleShiftTerm (k : ℕ) (e : O) : BandTerm :=
  .node (.node .root 1 (.old 1)) k (.old e)

private theorem omegaMultipleShiftTerm_valid {k : ℕ} (kp : 0<k) {a e : O}
    (ea : (ω:O)^a=a) (ea' : e<a) :
    (omegaMultipleShiftTerm k e).Valid a ∧ a≤(omegaMultipleShiftTerm k e).val a ∧
      (ω:O)^((omegaMultipleShiftTerm k e).val a)=omegaMultiplePower a k*ω^e := by
  let s := BandTerm.node .root 1 (.old 1)
  have ap := epsilon_pos ea
  have a1 := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have sv : s.val a=a+1 := by simp [s,BandTerm.val,ea]
  have sV : s.Valid a := by
    change True ∧ (1:O)<a ∧ a≤a ∧ 0<1 ∧ 1<ω^a ∧ a<s.val a
    rw [ea,sv]
    exact ⟨trivial,a1,le_rfl,by decide,a1,lt_add_one _⟩
  have ex : (ω:O)^(s.val a)=a*ω := by rw [sv,←epsilon_mul_omega_as_power ea]
  have big : a<a*ω := by
    simpa only [mul_one] using (isNormal_mul_right ap).strictMono one_lt_omega0
  have val : (omegaMultipleShiftTerm k e).val a=omegaMultipleExponent a k+e := by
    change (ω:O)^(s.val a)*k+e=_
    rw [ex,omegaMultipleExponent,mul_assoc]
  have h : a<(omegaMultipleShiftTerm k e).val a := by
    rw [val,omegaMultipleExponent,←mul_assoc]
    have L : a*ω≤a*ω*k := by
      simpa only [mul_one] using mul_le_mul_right (show (1:O)≤(k:O) by exact_mod_cast kp) (a*ω)
    exact big.trans_le (L.trans le_self_add)
  refine ⟨⟨sV,ea',by rw [sv]; exact le_self_add,kp,?_,h⟩,h.le,?_⟩
  · rw [ex]
    exact ea'.trans big
  · rw [val,opow_add,←omegaMultiplePower_pureExponent ea]

theorem omegaMultiple_coefficient_term {k : ℕ} (kp : 0<k) (floor : O) (V : O→O→O)
    (small : ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a → V a r<omegaMultiplePower a k)
    (lower : ∃ U : O→BandTerm, ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O, 0<c →
      ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧
        ∀ {a r : O}, (ω : O)^a=a → c<a → floor<a → r<a →
          (T r).Valid a ∧ (T r).val a=omegaMultiplePower a k*c+V a r :=
  coefficient_term_schema (fun a=>omegaMultiplePower a k) (omegaMultipleShiftTerm k)
    (omegaMultipleShiftTerm_valid kp) (fun ea=>omegaMultiplePower_gt_source ea kp) floor V small lower

theorem finite_omegaMultiple_coefficient_trace (hR : presents (·≤1) true R)
    {a c : O} (ea : (ω:O)^a=a) (cp : 0<c) (ca : c<a) {k : ℕ} (kp : 0<k) :
    ∃ S : Finset O, omegaMultiplePower a k*c∈S ∧
      (∀ x∈S,x≤omegaMultiplePower a k*c+scaleTail c) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω:O)^f a=f a → c<f a → omegaMultiplePower (f a) k≤f (omegaMultiplePower a k) →
          omegaMultiplePower (f a) k*c≤f (omegaMultiplePower a k*c) := by
  obtain ⟨S,_,_,mem,cap,_,force⟩ := finite_protected_pure_scale_trace hR ea
    (omegaMultipleExponent_ge a kp) (omegaMultipleExponent_inside hR ea k) c cp ca
  rw [←omegaMultiplePower_pureExponent ea] at mem cap force
  exact ⟨S,mem,cap,fun f cf kf ef cfa lo=>by
    simpa only [←omegaMultiplePower_pureExponent ef] using
      force f cf kf ef cfa (omegaMultipleExponent (f a) k)
        (omegaMultipleExponent_ge (f a) kp) (omegaMultipleExponent_inside hR ef k)
        (by simpa only [←omegaMultiplePower_pureExponent ef] using lo)⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.omegaMultiple_coefficient_term
#print axioms LogicUnity.CrossRepo.finite_omegaMultiple_coefficient_trace
