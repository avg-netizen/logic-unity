import LogicUnity.Lanes.AstraC4.NonpersistentPairDeterminants

/-! The nonzero finite difference on a singular two-state binary block
is a single off-diagonal entry in the image/kernel decomposition of f.
The radix equations then determine every ternary matrix. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

noncomputable section
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

private theorem singular_binary_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {F : Module.End ℝ V} (dim : finrank ℝ V = 2)
    (rf : finrank ℝ F.range = 1) (split : IsCompl F.range F.ker) :
    ∃ (b : Basis (Fin 2) ℝ V) (f : ℝ), f ≠ 0 ∧
      LinearMap.toMatrixAlgEquiv b F = !![f, 0; 0, 0] := by
  have kd := F.finrank_range_add_finrank_ker
  rw [dim, rf] at kd
  let e₁ : ℝ ≃ₗ[ℝ] F.range := LinearEquiv.ofFinrankEq _ _ (by simp [rf])
  let e₂ : ℝ ≃ₗ[ℝ] F.ker := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_self]; omega)
  let eqv := (e₁.prodCongr e₂).trans (F.range.prodEquivOfIsCompl F.ker split)
  let b := (Basis.finTwoProd ℝ).map eqv
  have b0 : b 0 ∈ F.range := by
    change eqv (Basis.finTwoProd ℝ 0) ∈ _
    rw [Basis.finTwoProd_zero]
    change (e₁ 1 : V) + (e₂ 0 : V) ∈ F.range
    simpa only [map_zero, Submodule.coe_zero, add_zero] using (e₁ 1).property
  have b1 : b 1 ∈ F.ker := by
    change eqv (Basis.finTwoProd ℝ 1) ∈ _
    rw [Basis.finTwoProd_one]
    change (e₁ 0 : V) + (e₂ 1 : V) ∈ F.ker
    simpa only [map_zero, Submodule.coe_zero, zero_add] using (e₂ 1).property
  let R := ternaryRestrict F.range F LinearMap.map_le_range
  obtain ⟨f, he, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one rf R
  have h0 : F (b 0) = f • b 0 := congrArg Subtype.val (LinearMap.congr_fun he ⟨b 0, b0⟩)
  have h1 : F (b 1) = 0 := b1
  have nz : f ≠ 0 := by
    intro h
    rw [h, zero_smul] at h0
    exact b.ne_zero 0 (Submodule.disjoint_def.mp split.disjoint _ b0 (show b 0 ∈ F.ker from h0))
  refine ⟨b, f, nz, ?_⟩
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply]
  fin_cases i <;> fin_cases j <;> simp [h0, h1]

private theorem diagonal_finite_difference {E : Mat₂} {f : ℝ} (hf : f≠0)
    (sq : E*E=0) (sep : E*!![f,0;0,0]*E=0) (ne : E≠0) :
    ∃ t : ℝ, t≠0 ∧ (E=!![0,t;0,0] ∨ E=!![0,0;t,0]) := by
  have entry {A B : Mat₂} (h : A=B) (i j : Fin 2) := congrArg (fun X : Mat₂=>X i j) h
  have H := entry sep 0 0
  have J := entry sep 1 1
  have K := entry sq 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at H J K
  have x : E 0 0=0 := by
    rcases H with (h|h)|h
    · exact h
    · exact (hf h).elim
    · exact h
  have yz : E 1 0=0 ∨ E 0 1=0 := by
    rcases J with (h|h)|h
    · exact Or.inl h
    · exact (hf h).elim
    · exact Or.inr h
  have w : E 1 1=0 := by
    have h : E 1 1*E 1 1=0 := by
      rcases yz with h|h <;> simpa [h] using K
    exact (mul_eq_zero.mp h).elim id id
  rcases yz with z|y
  · refine ⟨E 0 1,?_,Or.inl ?_⟩
    · intro h
      apply ne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [x,z,w,h]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [x,z,w]
  · refine ⟨E 1 0,?_,Or.inr ?_⟩
    · intro h
      apply ne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [x,y,w,h]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [x,y,w]

set_option maxHeartbeats 2500000 in
private theorem upper_radix {A B C : Mat₂} {f t : ℝ} (hf : f≠0) (ht : t≠0)
    (R : RadixRelations !![f,0;0,0] !![f,t;0,0] A B C) :
    let a := A 0 0
    A=!![a,0;0,a] ∧ B=!![a,a*t/f;0,-a] ∧ C=!![a,0;0,a] := by
  have entry {M N : Mat₂} (h : M=N) (i j : Fin 2) := congrArg (fun X : Mat₂=>X i j) h
  have a01 := entry R.f0 0 1
  have a10 := entry R.f0 1 0
  have b10 := entry R.f2 1 0
  have c01 := entry R.f2 0 1
  simp [Matrix.mul_apply,Fin.sum_univ_two,hf] at a01 a10 b10 c01
  have b00 := entry R.f1 0 0
  have b01 := entry R.f1 0 1
  have c00 := entry R.f2 0 0
  have a11 := entry R.t0 0 1
  have b11 := entry R.t1 0 1
  have c10 := entry R.t1 1 0
  have c11 := entry R.t2 0 1
  simp [Matrix.mul_apply,Fin.sum_univ_two,a01,a10,b10,c01,hf] at b00 b01 c00 a11 b11 c10 c11
  have be : B 0 0=A 0 0 := mul_left_cancel₀ hf (by simpa only [mul_comm (A 0 0) f] using b00)
  have ce : C 0 0=A 0 0 := (mul_left_cancel₀ hf (by simpa only [mul_comm (B 0 0) f] using c00)).trans be
  have ae : A 1 1=A 0 0 := mul_left_cancel₀ ht (by simpa only [be,mul_comm (A 0 0) t] using a11)
  have bp : B 0 1=A 0 0*t/f := (eq_div_iff hf).mpr (by simpa only [mul_comm (B 0 1) f] using b01)
  have bn : B 1 1= -A 0 0 := by
    rw [b01] at b11
    apply mul_left_cancel₀ ht
    linarith only [b11]
  have cl : C 1 1=A 0 0 :=
    mul_left_cancel₀ ht (by simpa only [ce,mul_comm (A 0 0) t] using c11)
  dsimp
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [a01,a10,b10,c01,be,ce,ae,bp,bn,c10,cl]

set_option maxHeartbeats 2500000 in
private theorem lower_radix {A B C : Mat₂} {f t : ℝ} (hf : f≠0) (ht : t≠0)
    (R : RadixRelations !![f,0;0,0] !![f,0;t,0] A B C) :
    let a := A 0 0
    A=!![a,0;0,0] ∧ B=!![a,0;0,a] ∧ C=!![a,0;t*a/f,0] := by
  have entry {M N : Mat₂} (h : M=N) (i j : Fin 2) := congrArg (fun X : Mat₂=>X i j) h
  have a01 := entry R.f0 0 1
  have a10 := entry R.f0 1 0
  have b10 := entry R.f2 1 0
  have c01 := entry R.f2 0 1
  simp [Matrix.mul_apply,Fin.sum_univ_two,hf] at a01 a10 b10 c01
  have b00 := entry R.f1 0 0
  have b01 := entry R.f1 0 1
  have c00 := entry R.f2 0 0
  have a11 := entry R.f1 1 0
  have b11 := entry R.t0 1 0
  have c10 := entry R.t1 1 0
  have c11 := entry R.t2 1 0
  simp [Matrix.mul_apply,Fin.sum_univ_two,a01,a10,b10,c01,hf,ht] at b00 b01 c00 a11 b11 c10 c11
  have be : B 0 0=A 0 0 := mul_left_cancel₀ hf (by simpa only [mul_comm (A 0 0) f] using b00)
  have ce : C 0 0=A 0 0 := (mul_left_cancel₀ hf (by simpa only [mul_comm (B 0 0) f] using c00)).trans be
  have bp : B 1 1=A 0 0 := mul_left_cancel₀ ht (by simpa only [mul_comm (B 1 1) t] using b11.symm)
  have cp : C 1 0=t*A 0 0/f := (eq_div_iff hf).mpr (by simpa only [be] using c10.symm)
  have cv : C 1 1=0 := by
    rw [ce,←c10,be] at c11
    have Z : C 1 1*t=0 := by linarith only [c11]
    exact (mul_eq_zero.mp Z).resolve_right ht
  dsimp
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [a01,a10,b10,c01,be,ce,bp,b01,a11,cp,cv]

/-- A finite nonmatching singular pair is one of two explicit radix forms.
The first has equal endpoint trits, the second a scalar middle trit.
Both force a directional zero for adjacent binary differences. -/
theorem nonpersistent_singular_pair_forms (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (p : Fin 2 ↪ Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range p)
    (hf : (localDigit I o .f).det=0)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0))
    (neq : (componentMinor I p .t).mulVecLin≠(componentMinor I p .f).mulVecLin) :
    ∃ (b : Basis (Fin 2) ℝ (Fin 2→ℝ)) (f t a : ℝ), f≠0 ∧ t≠0 ∧
    let Q := fun l => LinearMap.toMatrixAlgEquiv b (componentMinor I p l).mulVecLin
    Q .f=!![f,0;0,0] ∧
      ((Q .t=!![f,t;0,0] ∧ Q .d0=!![a,0;0,a] ∧ Q .d1=!![a,a*t/f;0,-a] ∧ Q .d2=!![a,0;0,a]) ∨
       (Q .t=!![f,0;t,0] ∧ Q .d0=!![a,0;0,0] ∧ Q .d1=!![a,0;0,a] ∧ Q .d2=!![a,0;t*a/f,0])) := by
  let Q := fun l => (componentMinor I p l).mulVecLin
  let F := Q .f
  let T := Q .t
  let E := T-F
  obtain ⟨rank,_,split⟩ := twoState_strict_singular_f_split I hw h00 hs o p actual hf
  obtain ⟨b,f,nz,diag⟩ := singular_binary_basis (by simp) rank split
  let M := LinearMap.toMatrixAlgEquiv b
  change M F=!![f,0;0,0] at diag
  have sq : E*E=0 := nonpersistent_pair_binary_difference_square_zero I o p actual finite
  have sep : E*F*E=0 := by
    have H := two_state_minor_word_zero_of_nonpersistent I o p actual finite [true,false,true] (by decide)
    simpa only [DifferenceSpace.word_cons,DifferenceSpace.word_nil,if_true,Bool.false_eq_true,if_false,mul_one,mul_assoc] using H
  have sq' : M E*M E=0 := by rw [←map_mul,sq,map_zero]
  have sep' : M E*!![f,0;0,0]*M E=0 := by rw [←diag,←map_mul,←map_mul,sep,map_zero]
  have ne' : M E≠0 := fun h=>neq (sub_eq_zero.mp (M.injective (h.trans (map_zero M).symm)))
  obtain ⟨t,tn,form⟩ := diagonal_finite_difference nz sq' sep' ne'
  have eqT : M T=M F+M E := by rw [←map_add]; congr 1; dsimp [E]; abel
  let a := M (Q .d0) 0 0
  refine ⟨b,f,t,a,nz,tn,diag,?_⟩
  have R := componentMinor_linearRadix I o p actual hw
  have transport {X Y Z W : Module.End ℝ (Fin 2→ℝ)} (h : X*Y=Z*W) :
      M X*M Y=M Z*M W := by rw [←map_mul,h,map_mul]
  have R' : RadixRelations (M F) (M T) (M (Q .d0)) (M (Q .d1)) (M (Q .d2)) :=
    ⟨transport R.f0,transport R.f1,transport R.f2,transport R.t0,transport R.t1,transport R.t2⟩
  rcases form with u|v
  · have H : M T=!![f,t;0,0] := by
      rw [eqT,diag,u]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [diag,H] at R'
    exact Or.inl ⟨H,upper_radix nz tn R'⟩
  · have H : M T=!![f,0;t,0] := by
      rw [eqT,diag,v]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [diag,H] at R'
    exact Or.inr ⟨H,lower_radix nz tn R'⟩

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.nonpersistent_singular_pair_forms

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

theorem nonpersistent_singular_pair_direction (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (p : Fin 2 ↪ Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range p)
    (hf : (localDigit I o .f).det=0)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    let F := (componentMinor I p .f).mulVecLin
    let E := (componentMinor I p .t).mulVecLin-F
    F*E=0 ∨ E*F=0 := by
  by_cases same : (componentMinor I p .t).mulVecLin=(componentMinor I p .f).mulVecLin
  · left
    simp [same]
  obtain ⟨b,f,t,a,_,_,df,digits⟩ := nonpersistent_singular_pair_forms I hw h00 hs o p actual hf finite same
  let M := LinearMap.toMatrixAlgEquiv b
  change M (componentMinor I p .f).mulVecLin=!![f,0;0,0] at df
  rcases digits with ⟨dt,_,_,_⟩|⟨dt,_,_,_⟩
  · change M (componentMinor I p .t).mulVecLin=!![f,t;0,0] at dt
    right
    apply M.injective
    rw [map_mul,map_sub,map_zero,dt,df]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · change M (componentMinor I p .t).mulVecLin=!![f,0;t,0] at dt
    left
    apply M.injective
    rw [map_mul,map_sub,map_zero,dt,df]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.nonpersistent_singular_pair_direction
