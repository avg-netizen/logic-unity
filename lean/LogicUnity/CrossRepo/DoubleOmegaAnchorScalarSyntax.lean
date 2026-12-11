import LogicUnity.CrossRepo.OmegaManyDoubleOmegaAnchors

/-! Syntax and protected scale traces for a proper old coefficient
of the double-omega anchor itself. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def doubleOmegaScalar (c a : O) : O := doubleOmegaAnchor a*c

private noncomputable def rootPlusAtom (e : O) : BandTerm :=
  if e=0 then .root else .node .root 1 (.old e)

private theorem rootPlusAtom_ok {a e : O} (ea : (ω:O)^a=a) (ea' : e<a) :
    (rootPlusAtom e).Valid a ∧ (rootPlusAtom e).val a=a+e := by
  by_cases ez : e=0
  · subst e
    simp [rootPlusAtom,BandTerm.val,BandTerm.Valid]
  exact ⟨by
    simp only [rootPlusAtom,if_neg ez,BandTerm.Valid,BandTerm.val,ea,Nat.cast_one,mul_one,true_and,
      le_refl,Nat.zero_lt_succ]
    exact ⟨ea',ea',lt_add_of_pos_right _ (pos_of_ne_zero ez)⟩,
    by simp [rootPlusAtom,ez,BandTerm.val,ea]⟩

private noncomputable def doubleOmegaScalarExp (e : O) : BandTerm :=
  .node (.node .root 1 (.old 1)) 2 (rootPlusAtom e)

private theorem doubleOmegaScalarExp_ok {a e : O} (ea : (ω:O)^a=a) (eA : e<a) :
    (doubleOmegaScalarExp e).Valid a ∧ a≤(doubleOmegaScalarExp e).val a ∧
      (ω:O)^((doubleOmegaScalarExp e).val a)=doubleOmegaAnchor a*ω^e := by
  let H := BandTerm.node .root 1 (.old 1)
  have h1 := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have HV : H.Valid a := by
    change True ∧ (1:O)<a ∧ a≤a ∧ 0<(1:ℕ) ∧ 1<ω^a ∧ a<H.val a
    have V : H.val a=a+1 := by simp [H,BandTerm.val,ea]
    rw [ea,V]
    exact ⟨trivial,h1,le_rfl,by decide,h1,lt_add_one _⟩
  have Hω : (ω:O)^(H.val a)=a*ω := by simp [H,BandTerm.val,ea,opow_add_one]
  obtain ⟨tail,tEq⟩ := rootPlusAtom_ok ea eA
  have lim : (rootPlusAtom e).val a<(ω:O)^(H.val a) := by
    rw [tEq,Hω]
    calc a+e<a+a := (isNormal_add_right _).strictMono eA
      _=a*(2:O) := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
      _<a*ω := (isNormal_mul_right (epsilon_pos ea)).strictMono (natCast_lt_omega0 2)
  have L : a<(doubleOmegaScalarExp e).val a := by
    change a<(ω:O)^(H.val a)*(2:ℕ)+(rootPlusAtom e).val a
    rw [Hω]
    have ap := (isNormal_mul_right (epsilon_pos ea)).strictMono one_lt_omega0
    have old : a<a*ω := by simpa only [mul_one] using ap
    have two : a*ω≤(a*ω)*(2:O) := by
      simpa only [mul_one] using mul_le_mul_right (show (1:O)≤2 by norm_num) (a*ω)
    exact old.trans_le (two.trans le_self_add)
  refine ⟨⟨HV,tail,?_,by decide,lim,L⟩,L.le,?_⟩
  · change a≤H.val a
    simp [H,BandTerm.val,ea,le_self_add]
  · have E : (doubleOmegaScalarExp e).val a=multipleSuccessorExponent a 2 1+e := by
      change (ω:O)^(H.val a)*(2:ℕ)+(rootPlusAtom e).val a=_
      rw [Hω,tEq]
      simp only [multipleSuccessorExponent,mul_add,Nat.cast_one,mul_one,←mul_assoc,add_assoc]
    rw [E,opow_add,doubleOmegaAnchor,multipleSuccessorPower_as_pure ea]

theorem doubleOmegaScalar_term (floor : O) (V : O→O→O)
    (small : ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a → V a r<doubleOmegaAnchor a)
    (lower : ∃ U : O→BandTerm, ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r)
    (c : O) (cp : 0<c) :
    ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧
      ∀ {a r : O}, (ω:O)^a=a → c<a → floor<a → r<a →
        (T r).Valid a ∧ (T r).val a=doubleOmegaScalar c a+V a r :=
  coefficient_term_schema doubleOmegaAnchor doubleOmegaScalarExp doubleOmegaScalarExp_ok
    (fun ea=>epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1) floor V small lower c cp

private theorem scalarExponent_inside (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    multipleSuccessorExponent a 2 1<nextEpsLevel hR a 0 := by
  let b := nextEpsLevel hR a 0
  obtain ⟨eb,ab⟩ := (nextEpsLevel_isLeast hR a 0).1
  change (ω:O)^b=b at eb
  have P : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  simp only [multipleSuccessorExponent,Nat.cast_one,mul_add,mul_one]
  exact P (omegaMultipleExponent_inside hR ea 2) ab

theorem finite_doubleOmegaScalar_trace (hR : presents (·≤1) true R)
    {a c : O} (ea : (ω:O)^a=a) (cp : 0<c) (ca : c<a) :
    ∃ S : Finset O, doubleOmegaScalar c a∈S ∧
      (∀ x∈S,x≤doubleOmegaScalar c a+scaleTail c) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω:O)^f a=f a → c<f a → doubleOmegaAnchor (f a)≤f (doubleOmegaAnchor a) →
          doubleOmegaScalar c (f a)≤f (doubleOmegaScalar c a) := by
  obtain ⟨S,_,_,mem,cap,_,force⟩ := finite_protected_pure_scale_trace hR ea
    (multipleSuccessorExponent_lower ea (by decide) 1) (scalarExponent_inside hR ea) c cp ca
  have E : (ω:O)^(multipleSuccessorExponent a 2 1)=doubleOmegaAnchor a :=
    (multipleSuccessorPower_as_pure ea 2 1).symm
  rw [E] at mem cap force
  refine ⟨S,mem,cap,fun f C fix ef cf F=>?_⟩
  have Ef : (ω:O)^(multipleSuccessorExponent (f a) 2 1)=doubleOmegaAnchor (f a) :=
    (multipleSuccessorPower_as_pure ef 2 1).symm
  have J := force f C fix ef cf (multipleSuccessorExponent (f a) 2 1)
    (multipleSuccessorExponent_lower ef (by decide) 1) (scalarExponent_inside hR ef) (Ef.symm ▸ F)
  rwa [Ef] at J

theorem doubleOmegaScalar_buffer_iff (hR : presents (·≤1) true R)
    {a c : O} (ea : (ω:O)^a=a) (c1 : 1<c) (ca : c<a) :
    R 1 a (doubleOmegaScalar c a+scaleTail c) ↔ R 1 a (doubleOmegaScalar c a) := by
  have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
  change a<doubleOmegaAnchor a at A
  have lo : a<doubleOmegaScalar c a := A.trans_le (by
    simpa only [doubleOmegaScalar,mul_one] using mul_le_mul_right c1.le (doubleOmegaAnchor a))
  refine ⟨fun H=>rowOne_between hR le_rfl lo.le le_self_add H,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have big : doubleOmegaScalar c a<nextEpsLevel hR a 0 := by
    have E : doubleOmegaAnchor a*a=multipleSuccessorPower a 2 2 := (multipleSuccessorPower_step 2 1).symm
    exact ((mul_le_mul_right ca.le _).trans_eq E).trans_lt (multipleSuccessorPower_inside hR ea 2 2)
  have ne : (ω:O)^(doubleOmegaScalar c a)≠doubleOmegaScalar c a :=
    fun eq=>big.not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨eq,lo⟩)
  have cap : nonEpsilonCap (doubleOmegaScalar c a)=doubleOmegaScalar c a+scaleTail c := by
    unfold doubleOmegaScalar doubleOmegaAnchor
    rw [multipleSuccessorPower_as_pure ea]
    exact pure_coefficient_actual_cap ea c1 ca (multipleSuccessorExponent_lower ea (by decide) 1)
      ⟨_,rfl⟩
  rw [rowOne_iff_nonEpsilonCap hR ne,cap]
  exact ⟨le_self_add,le_rfl⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finite_doubleOmegaScalar_trace
#print axioms LogicUnity.CrossRepo.doubleOmegaScalar_buffer_iff
