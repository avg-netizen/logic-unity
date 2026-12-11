import LogicUnity.Lanes.AstraC4.RegularFinitePairMiddle
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! When all five radix digits are regular on a finite-difference
plane, both adjacent ternary differences come from the same
square-zero translation. It supplies a second killing direction
without requiring either ternary digit to vanish. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module DifferenceSpace

noncomputable section
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

private theorem adjugate_two_eq (F : Mat₂) : F.adjugate=F.trace • (1 : Mat₂)-F := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace,Matrix.one_apply,Fin.sum_univ_two] <;> ring

private theorem difference_inv_difference_zero {F E : Mat₂} (sq : E*E=0) (sep : E*F*E=0) :
    E*F⁻¹*E=0 := by
  rw [Matrix.inv_def,adjugate_two_eq,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,mul_one,sq,sep,smul_zero,sub_zero,smul_zero]

set_option maxHeartbeats 2000000 in
theorem regular_radix_nilpotent_translation {F T A B C : Mat₂}
    (R : RadixRelations F T A B C) (hf : F.det≠0) (hb : B.det≠0)
    (sq : (T-F)*(T-F)=0) (sep : (T-F)*F*(T-F)=0) :
    ∃ N : Mat₂, N*N=0 ∧ T-F=F*N ∧ B-A=A*N ∧ C-B=A*N ∧
      N*F=F*N+F*N ∧ N*A=A*N+A*N+A*N ∧
      (T-F)*(B-A)=0 ∧ (B-A)*(T-F)=0 := by
  obtain ⟨X,_,hx,hbX,hcX,hXf,hXa⟩ := radix_translation R hf hb
  let N := X-1
  have uf : IsUnit F := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hf)
  have inverse : F*F⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf)
  have nX : X=1+N := by dsimp [N]; abel
  have E : T-F=F*N := by dsimp [N]; rw [mul_sub,mul_one,hx]
  have nI : N=F⁻¹*(T-F) := by
    apply uf.mul_left_cancel
    rw [←mul_assoc,inverse,one_mul,E]
  have N2 : N*N=0 := by
    rw [nI]
    have K := difference_inv_difference_zero sq sep
    have W : (F⁻¹*(T-F))*(F⁻¹*(T-F))=F⁻¹*((T-F)*F⁻¹*(T-F)) := by noncomm_ring
    rw [W,K,mul_zero]
  have X2 : X^2=1+N+N := by
    rw [nX]
    calc
      (1+N)^2=1+N+N+N*N := by noncomm_ring
      _=1+N+N := by rw [N2,add_zero]
  have X3 : X^3=1+N+N+N := by
    rw [pow_succ,X2,nX]
    calc
      (1+N+N)*(1+N)=1+N+N+N+N*N+N*N := by noncomm_ring
      _=1+N+N+N := by rw [N2,add_zero,add_zero]
  have bf : B-A=A*N := by rw [hbX,nX,mul_add,mul_one]; abel
  have cb : C-B=A*N := by rw [hcX,hbX,X2,nX]; noncomm_ring
  have f : N*F=F*N+F*N := by
    rw [X2,nX,add_mul,mul_add,mul_add,one_mul,mul_one] at hXf
    exact add_left_cancel (by simpa only [add_assoc] using hXf)
  have a : N*A=A*N+A*N+A*N := by
    rw [X3,nX,add_mul,mul_add,mul_add,mul_add,one_mul,mul_one] at hXa
    exact add_left_cancel (by simpa only [add_assoc] using hXa)
  refine ⟨N,N2,E,bf,cb,f,a,?_,?_⟩
  · rw [E,bf,mul_assoc F,←mul_assoc N,a]
    simp only [add_mul,mul_assoc,N2,mul_zero,add_zero]
  · rw [E,bf,mul_assoc A,←mul_assoc N,f]
    simp only [add_mul,mul_assoc,N2,mul_zero,add_zero]

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.regular_radix_nilpotent_translation
