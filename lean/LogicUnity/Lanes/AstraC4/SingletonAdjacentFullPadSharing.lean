import LogicUnity.Lanes.AstraC4.SingletonAdjacentPadSharing

/-! Positive matching neighbors also give shared *offset* coefficients
once an extra right-hand difference removes the homogeneous coordinate.
This protects the actual affine model, not just its leading block. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private abbrev H := Fin 5→ℝ
private abbrev hF (I : MatrixInterp 4) := (I.mat .f).mulVecLin
private abbrev hE (I : MatrixInterp 4) := (I.mat .t-I.mat .f).mulVecLin
private abbrev lF (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev lE (I : MatrixInterp 4) := (leading I .t-leading I .f).mulVecLin
private abbrev first (x : H) : V4 := fun i=>x i.castSucc

private theorem ctx_leading (I : MatrixInterp 4) (p : List Sym) (x : H)
    (hx : x (Fin.last 4)=0) :
    (I.eval p *ᵥ x) (Fin.last 4)=0 ∧
      first (I.eval p *ᵥ x)=(I.eval p).submatrix Fin.castSucc Fin.castSucc *ᵥ first x := by
  constructor
  · simpa only [Matrix.mulVec,dotProduct,I.eval_bottom,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] using hx
  · funext i
    change (I.eval p *ᵥ x) i.castSucc=_
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,hx,mul_zero,add_zero]
    rfl

private theorem word_mat {n : ℕ} (F E : Matrix (Fin n) (Fin n) ℝ)
    (w : List Bool) (v : Fin n→ℝ) :
    word F.mulVecLin E.mulVecLin w v=bitTerm F E w *ᵥ v := by
  induction w with
  | nil=>simp [DifferenceSpace.word,bitTerm]
  | cons b w ih=>cases b <;>
    simp [DifferenceSpace.word_cons,bitTerm,Module.End.mul_apply,ih,Matrix.mulVec_mulVec]

theorem full_coefficient_agrees_of_leading (I : MatrixInterp 4) (a b : List Sym)
    (l : List Bool)
    (same : ∀ (r : List Bool) (x : V4), 1≤r.count true →
      word (lF I) (lE I) l
        ((I.eval a).submatrix Fin.castSucc Fin.castSucc *ᵥ word (lF I) (lE I) r x) =
      word (lF I) (lE I) l
        ((I.eval b).submatrix Fin.castSucc Fin.castSucc *ᵥ word (lF I) (lE I) r x))
    (r : List Bool) (hr : 2≤r.count true) (tail : List Sym) :
    fullSplitCoefficient I a tail l r=fullSplitCoefficient I b tail l r := by
  let Z : Submodule ℝ H := (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5=>ℝ) (Fin.last 4)).ker
  let J : Module.End ℝ H := word (hF I) (hE I) l *
      ((I.eval a).mulVecLin-(I.eval b).mulVecLin)
  let x : H := fun i=>I.eval tail i (Fin.last 4)
  have enters : wordSpace (hF I) (hE I) x 1≤Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact homogeneous_difference_last_zero I w hw x
  have kills (y : H) (hy : y∈Z) : wordSpace (hF I) (hE I) y 1≤J.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    let v := word (hF I) (hE I) w y
    have R := homogeneous_difference_on_leading I w y hy
    have RF := R.2
    change first v=word (lF I) (lE I) w (first y) at RF
    have A := ctx_leading I a v R.1
    have B := ctx_leading I b v R.1
    have LA := homogeneous_difference_on_leading I l _ A.1
    have LB := homogeneous_difference_on_leading I l _ B.1
    have fa := LA.2
    have fb := LB.2
    change first (word (hF I) (hE I) l (I.eval a *ᵥ v))=
      word (lF I) (lE I) l (first (I.eval a *ᵥ v)) at fa
    change first (word (hF I) (hE I) l (I.eval b *ᵥ v))=
      word (lF I) (lE I) l (first (I.eval b *ᵥ v)) at fb
    have eq : word (hF I) (hE I) l (I.eval a *ᵥ v)=word (hF I) (hE I) l (I.eval b *ᵥ v) := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_ ) i
      · exact LA.1.trans LB.1.symm
      · have H : first (word (hF I) (hE I) l (I.eval a *ᵥ v)) =
            first (word (hF I) (hE I) l (I.eval b *ᵥ v)) := by
          rw [fa,fb,A.2,B.2,RF]
          exact same w (first y) hw
        exact congrFun H j
    change J v=0
    simpa only [J,Module.End.mul_apply,LinearMap.sub_apply,map_sub,Matrix.mulVecLin_apply] using sub_eq_zero.mpr eq
  have zero := wordSpace_le_of_filtration (hF I) (hE I) x enters kills
    (word_mem (hF I) (hE I) x (1+1) r hr)
  let v := word (hF I) (hE I) r x
  change J v=0 at zero
  have eq : word (hF I) (hE I) l (I.eval a *ᵥ v)=word (hF I) (hE I) l (I.eval b *ᵥ v) := by
    apply sub_eq_zero.mp
    simpa only [J,Module.End.mul_apply,LinearMap.sub_apply,map_sub,Matrix.mulVecLin_apply] using zero
  have pv := congrArg (fun z : H=>(I.mat .lmark *ᵥ z) 0) eq
  simp only [v,word_mat,Matrix.mulVec_mulVec,Matrix.mul_assoc] at pv
  simpa only [fullSplitCoefficient,x,Matrix.mulVec,dotProduct,Matrix.mul_apply,←Finset.sum_mul,
    Matrix.mul_assoc] using pv

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.full_coefficient_agrees_of_leading
