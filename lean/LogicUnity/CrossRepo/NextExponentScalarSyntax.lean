import LogicUnity.CrossRepo.DoubleOmegaHeldScalarBoundary

/-! A proper old scalar coefficient of any fixed later power K_j.
The exponent includes the finite multiple a*j below a*omega. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def nextExponentScalar (j : ℕ) (c a : O) : O := multipleSuccessorPower a 2 j*c

theorem nextExponentScalar_diagonal (j : ℕ) (a : O) :
    nextExponentScalar j a a=multipleSuccessorPower a 2 (j+1) :=
  (multipleSuccessorPower_step 2 j).symm

private def finitely_shifted_exponent (j : ℕ) (e : O) : BandTerm :=
  .node (.node .root 1 (.old 1)) 2 (.node .root j (.old e))

private theorem finitely_shifted_exponent_ok {j : ℕ} (ji : 2≤j)
    {a e : O} (ea : (ω:O)^a=a) (eA : e<a) :
    (finitely_shifted_exponent j e).Valid a ∧ a≤(finitely_shifted_exponent j e).val a ∧
      (ω:O)^((finitely_shifted_exponent j e).val a)=multipleSuccessorPower a 2 j*ω^e := by
  let H := BandTerm.node .root 1 (.old 1)
  let U := BandTerm.node .root j (.old e)
  have h1 := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  have HV : H.Valid a := by
    change True ∧ (1:O)<a ∧ a≤a ∧ 0<(1:ℕ) ∧ 1<ω^a ∧ a<H.val a
    have V : H.val a=a+1 := by simp [H,BandTerm.val,ea]
    rw [ea,V]
    exact ⟨trivial,h1,le_rfl,by decide,h1,lt_add_one _⟩
  have Hω : (ω:O)^(H.val a)=a*ω := by simp [H,BandTerm.val,ea,opow_add_one]
  have VE : U.val a=a*(j:O)+e := by simp only [U,BandTerm.val,ea]
  have jbig : (1:O)<(j:O) := by exact_mod_cast (show 1<j by omega)
  have UV : U.Valid a := by
    refine ⟨trivial,eA,le_rfl,by omega,by simpa only [BandTerm.val,ea] using eA,?_⟩
    rw [VE]
    have H := (isNormal_mul_right (epsilon_pos ea)).strictMono jbig
    exact (by simpa only [mul_one] using H : a<a*(j:O)).trans_le le_self_add
  have lim : U.val a<(ω:O)^(H.val a) := by
    rw [VE,Hω]
    calc
      a*(j:O)+e<a*(j:O)+a := (isNormal_add_right _).strictMono eA
      _=a*((j+1:ℕ):O) := by rw [Nat.cast_succ,mul_add,mul_one]
      _<a*ω := (isNormal_mul_right (epsilon_pos ea)).strictMono (natCast_lt_omega0 (j+1))
  have L : a<(finitely_shifted_exponent j e).val a := by
    change a<(ω:O)^(H.val a)*(2:ℕ)+U.val a
    rw [Hω]
    have ap := (isNormal_mul_right (epsilon_pos ea)).strictMono one_lt_omega0
    have old : a<a*ω := by simpa only [mul_one] using ap
    have two : a*ω≤(a*ω)*((2:ℕ):O) := by
      simpa only [mul_one,Nat.cast_two] using mul_le_mul_right (show (1:O)≤2 by norm_num) (a*ω)
    exact old.trans_le (two.trans le_self_add)
  refine ⟨⟨HV,UV,?_,by decide,lim,L⟩,L.le,?_⟩
  · change a≤H.val a
    simp [H,BandTerm.val,ea,le_self_add]
  · have E : (finitely_shifted_exponent j e).val a=multipleSuccessorExponent a 2 j+e := by
      change (ω:O)^(H.val a)*(2:ℕ)+U.val a=_
      rw [Hω,VE]
      simp only [multipleSuccessorExponent,mul_add,←mul_assoc,add_assoc]
    rw [E,opow_add,multipleSuccessorPower_as_pure ea]

theorem nextExponentScalar_term {j : ℕ} (ji : 2≤j) (floor : O) (V : O→O→O)
    (small : ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a → V a r<multipleSuccessorPower a 2 j)
    (lower : ∃ U : O→BandTerm, ∀ {a r : O}, (ω:O)^a=a → floor<a → r<a →
      (U r).Valid a ∧ (U r).val a=V a r)
    (c : O) (cp : 0<c) :
    ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧
      ∀ {a r : O}, (ω:O)^a=a → c<a → floor<a → r<a →
        (T r).Valid a ∧ (T r).val a=nextExponentScalar j c a+V a r :=
  coefficient_term_schema (fun a=>multipleSuccessorPower a 2 j) (finitely_shifted_exponent j)
    (finitely_shifted_exponent_ok ji)
    (fun ea=>epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j) floor V small lower c cp

theorem finite_nextExponentScalar_trace (hR : presents (·≤1) true R)
    {j : ℕ} {a c : O} (ea : (ω:O)^a=a) (cp : 0<c) (ca : c<a) :
    ∃ S : Finset O, nextExponentScalar j c a∈S ∧
      (∀ x∈S,x≤nextExponentScalar j c a+scaleTail c) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x<a → f x=x) →
        (ω:O)^f a=f a → c<f a → multipleSuccessorPower (f a) 2 j≤f (multipleSuccessorPower a 2 j) →
          nextExponentScalar j c (f a)≤f (nextExponentScalar j c a) := by
  have ex : multipleSuccessorExponent a 2 j<nextEpsLevel hR a 0 := by
    apply (right_le_opow _ one_lt_omega0).trans_lt
    rw [←multipleSuccessorPower_as_pure ea]
    exact multipleSuccessorPower_inside hR ea 2 j
  obtain ⟨S,_,_,mem,cap,_,force⟩ := finite_protected_pure_scale_trace hR ea
    (multipleSuccessorExponent_lower ea (by decide) j) ex c cp ca
  rw [←multipleSuccessorPower_as_pure ea] at mem cap force
  refine ⟨S,mem,cap,fun f C fix ef cf F=>?_⟩
  have Ef : (ω:O)^(multipleSuccessorExponent (f a) 2 j)=multipleSuccessorPower (f a) 2 j :=
    (multipleSuccessorPower_as_pure ef 2 j).symm
  have exf : multipleSuccessorExponent (f a) 2 j<nextEpsLevel hR (f a) 0 := by
    apply (right_le_opow _ one_lt_omega0).trans_lt
    rw [Ef]
    exact multipleSuccessorPower_inside hR ef 2 j
  have J := force f C fix ef cf (multipleSuccessorExponent (f a) 2 j)
    (multipleSuccessorExponent_lower ef (by decide) j) exf (Ef.symm ▸ F)
  rwa [Ef] at J

theorem nextExponentScalar_buffer_iff (hR : presents (·≤1) true R)
    {j : ℕ} {a c : O} (ea : (ω:O)^a=a) (c1 : 1<c) (ca : c<a) :
    R 1 a (nextExponentScalar j c a+scaleTail c) ↔ R 1 a (nextExponentScalar j c a) := by
  have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j
  have lo : a<nextExponentScalar j c a := A.trans_le (by
    simpa only [nextExponentScalar,mul_one] using mul_le_mul_right c1.le (multipleSuccessorPower a 2 j))
  refine ⟨fun H=>rowOne_between hR le_rfl lo.le le_self_add H,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have big : nextExponentScalar j c a<nextEpsLevel hR a 0 :=
    ((mul_le_mul_right ca.le _).trans_eq (nextExponentScalar_diagonal j a)).trans_lt
      (multipleSuccessorPower_inside hR ea 2 (j+1))
  have ne : (ω:O)^(nextExponentScalar j c a)≠nextExponentScalar j c a :=
    fun eq=>big.not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨eq,lo⟩)
  have cap : nonEpsilonCap (nextExponentScalar j c a)=nextExponentScalar j c a+scaleTail c := by
    unfold nextExponentScalar
    rw [multipleSuccessorPower_as_pure ea]
    exact pure_coefficient_actual_cap ea c1 ca (multipleSuccessorExponent_lower ea (by decide) j)
      ⟨_,rfl⟩
  rw [rowOne_iff_nonEpsilonCap hR ne,cap]
  exact ⟨le_self_add,le_rfl⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finite_nextExponentScalar_trace
#print axioms LogicUnity.CrossRepo.nextExponentScalar_buffer_iff
