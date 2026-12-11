import LogicUnity.CrossRepo.HigherOmegaPowerSentinels

/-! Shift the inherited Cantor coefficient witnesses to each new
protected successor power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem higherOmegaPower_mul_inside (hR : presents (·≤1) true R) {a c : O}
    (ea : (ω : O)^a=a) (ca : c≤a) (n : ℕ) :
    higherOmegaPower a n*c<nextEpsLevel hR a 0 :=
  (mul_le_mul_right ca _).trans_lt
    ((higherOmegaPower_step n).symm ▸ higherOmegaPower_inside hR ea (n+1))

theorem higherOmegaPower_coefficient_cap {a c : O} (ea : (ω : O)^a=a)
    (hc : 1<c) (ca : c<a) (n : ℕ) :
    nonEpsilonCap (higherOmegaPower a n*c)=higherOmegaPower a n*c+scaleTail c := by
  rw [higherOmegaPower_as_pure ea]
  exact pure_coefficient_actual_cap ea hc ca (higherOmegaExponent_lower ea n) ⟨_,rfl⟩

theorem higherOmegaPower_coefficient_buffer_iff (hR : presents (·≤1) true R)
    {a c : O} (ea : (ω : O)^a=a) (hc : 1<c) (ca : c<a) (n : ℕ) :
    R 1 a (higherOmegaPower a n*c+scaleTail c) ↔ R 1 a (higherOmegaPower a n*c) := by
  have base : higherOmegaPower a n≤higherOmegaPower a n*c := by
    simpa only [mul_one] using mul_le_mul_right hc.le (higherOmegaPower a n)
  have lt := (epsilon_lt_higherOmegaPower ea n).trans_le base
  refine ⟨fun h=>rowOne_between hR le_rfl lt.le le_self_add h,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have no : (ω : O)^(higherOmegaPower a n*c)≠higherOmegaPower a n*c := fun eq =>
    (higherOmegaPower_mul_inside hR ea ca.le n).not_ge
      ((nextEpsLevel_isLeast hR a 0).2 ⟨eq,lt⟩)
  rw [rowOne_iff_nonEpsilonCap hR no,higherOmegaPower_coefficient_cap ea hc ca n]
  exact ⟨le_self_add,le_rfl⟩

private noncomputable def epsilonMultiplierTerm (n : ℕ) (e : O) : BandTerm :=
  if n=0 then .old e else if n=1 ∧ e=0 then .root else .node .root n (.old e)

private theorem epsilonMultiplierTerm_valid (n : ℕ) {a e : O}
    (ea : (ω : O)^a=a) (eA : e<a) :
    (epsilonMultiplierTerm n e).Valid a ∧
      (epsilonMultiplierTerm n e).val a=a*(n:O)+e := by
  classical
  by_cases z : n=0
  · subst n
    simp [epsilonMultiplierTerm,BandTerm.Valid,BandTerm.val,eA]
  · by_cases one : n=1 ∧ e=0
    · obtain ⟨rfl,rfl⟩ := one
      simp [epsilonMultiplierTerm,BandTerm.Valid,BandTerm.val]
    · simp only [epsilonMultiplierTerm,if_neg z,if_neg one,BandTerm.val,ea]
      refine ⟨⟨trivial,eA,le_rfl,by omega,ea.symm ▸ eA,?_⟩,trivial⟩
      simp only [BandTerm.val,ea]
      by_cases h : n=1
      · subst n
        rw [Nat.cast_one,mul_one]
        exact lt_add_of_pos_right _ (pos_of_ne_zero (fun e0=>one ⟨rfl,e0⟩))
      · have gt : a<a*(n:O) := by
          simpa only [mul_one] using (isNormal_mul_right (epsilon_pos ea)).strictMono
            (show (1:O)<(n:O) by exact_mod_cast (show 1<n by omega))
        exact gt.trans_le le_self_add

private noncomputable def higherOmegaExponentTerm (n : ℕ) (e : O) : BandTerm :=
  .node (.node .root 1 (.old 1)) 1 (epsilonMultiplierTerm n e)

private theorem higherOmegaExponentTerm_valid (n : ℕ) {a e : O} (ea : (ω : O)^a=a) (eA : e<a) :
    (higherOmegaExponentTerm n e).Valid a ∧ a≤(higherOmegaExponentTerm n e).val a ∧
    (ω : O)^((higherOmegaExponentTerm n e).val a)=higherOmegaPower a n*ω^e := by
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
  obtain ⟨uv,ue⟩ := epsilonMultiplierTerm_valid n ea eA
  have ub : (epsilonMultiplierTerm n e).val a<a*ω := by
    rw [ue]
    calc a*(n:O)+e<a*(n:O)+a := (isNormal_add_right _).strictMono eA
    _ = a*((n:O)+1) := by rw [mul_add,mul_one]
    _ < a*ω := (isNormal_mul_right (epsilon_pos ea)).strictMono (by
      simpa only [Nat.cast_succ] using natCast_lt_omega0 (n+1))
  have val : (higherOmegaExponentTerm n e).val a=higherOmegaExponent a n+e := by
    change ω^(s.val a)*((1:ℕ):O)+(epsilonMultiplierTerm n e).val a=_
    simp only [Nat.cast_one,mul_one,ex,ue,higherOmegaExponent,mul_add,add_assoc]
  have headBig : a<(higherOmegaExponentTerm n e).val a := by
    rw [val,higherOmegaExponent,mul_add]
    exact large.trans_le (le_self_add.trans le_self_add)
  refine ⟨⟨sV,uv,by change a≤s.val a; rw [sv]; exact le_self_add,by decide,ex.symm ▸ ub,headBig⟩,
    headBig.le,?_⟩
  rw [val,opow_add,←higherOmegaPower_as_pure ea]

theorem higherOmegaPower_coefficient_term (n : ℕ) (floor : O) (V : O→O→O)
    (small : ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a → V a r<higherOmegaPower a n)
    (lower : ∃ U : O→BandTerm, ∀ {a r : O}, (ω : O)^a=a → floor<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r) :
    ∀ c : O, 0<c →
      ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧
        ∀ {a r : O}, (ω : O)^a=a → c<a → floor<a → r<a →
          (T r).Valid a ∧ (T r).val a=higherOmegaPower a n*c+V a r :=
  coefficient_term_schema (fun a=>higherOmegaPower a n) (higherOmegaExponentTerm n)
    (higherOmegaExponentTerm_valid n) (fun ea=>epsilon_lt_higherOmegaPower ea n) floor V small lower

theorem finite_higherOmegaPower_coefficient_trace (hR : presents (·≤1) true R)
    {a c : O} (ea : (ω : O)^a=a) (cp : 0<c) (ca : c<a) (n : ℕ) :
    ∃ S : Finset O, higherOmegaPower a n*c∈S ∧
      (∀ x∈S,x≤higherOmegaPower a n*c+scaleTail c) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω : O)^f a=f a → c<f a →
        higherOmegaPower (f a) n≤f (higherOmegaPower a n) →
          higherOmegaPower (f a) n*c≤f (higherOmegaPower a n*c) := by
  obtain ⟨S,_,_,cx,cap,_,force⟩ := finite_protected_pure_scale_trace hR ea
    (higherOmegaExponent_lower ea n) (higherOmegaExponent_inside hR ea n) c cp ca
  rw [←higherOmegaPower_as_pure ea] at cx cap force
  exact ⟨S,cx,cap,fun f cf kf ef cfa lo=>by
    simpa only [←higherOmegaPower_as_pure ef] using
      force f cf kf ef cfa (higherOmegaExponent (f a) n)
        (higherOmegaExponent_lower ef n) (higherOmegaExponent_inside hR ef n)
        (by simpa only [←higherOmegaPower_as_pure ef] using lo)⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.higherOmegaPower_coefficient_term
#print axioms LogicUnity.CrossRepo.finite_higherOmegaPower_coefficient_trace
