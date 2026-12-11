import LogicUnity.Lanes.AstraC4.TernaryInnerLine
import LogicUnity.Lanes.AstraC4.StrictTernaryGeometry
import LogicUnity.Lanes.AstraC4.MarkedDegreeFinite

/-! The incident ternary kernel forces finite marked degree through a binary invariant flag. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module
noncomputable section

private def firstCoords {d : ℕ} : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj i.castSucc

private def homogeneousLift {d : ℕ} (S : Submodule ℝ (Fin d → ℝ)) :
    Submodule ℝ (Fin (d + 1) → ℝ) :=
  (LinearMap.proj (Fin.last d)).ker ⊓ S.comap firstCoords

private theorem last_mulVec {d : ℕ} (I : MatrixInterp d) (s : Sym) (x : Fin (d+1) → ℝ) :
    (I.mat s *ᵥ x) (Fin.last d) = x (Fin.last d) := by
  simp [Matrix.mulVec,dotProduct,I.bottom_row]

private theorem first_mulVec {d : ℕ} (I : MatrixInterp d) (s : Sym) {x : Fin (d+1) → ℝ}
    (hx : x (Fin.last d) = 0) :
    firstCoords (I.mat s *ᵥ x) = leading I s *ᵥ firstCoords x := by
  funext i
  change (I.mat s *ᵥ x) i.castSucc = _
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,hx,mul_zero,add_zero]
  rfl

private theorem flag_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F E : Module.End ℝ V) (r : V) (k : ℕ) {P Q : Submodule ℝ V}
    (prev : DifferenceSpace.wordSpace F E r k ≤ P)
    (diff : ∀ x ∈ P, E x ∈ Q) (inv : ∀ x ∈ Q, F x ∈ Q) :
    DifferenceSpace.wordSpace F E r (k+1) ≤ Q := by
  rw [DifferenceSpace.wordSpace_succ]
  apply Submodule.span_le.mpr
  rintro x ⟨a,v,hv,rfl⟩
  induction a with
  | zero => simpa using diff v (prev hv)
  | succ a ih => simpa [pow_succ',Module.End.mul_apply] using inv _ ih

/-- A binary difference taking the leading space into U, taking U into W, and
killing W gives marked degree at most three. The first difference kills the
homogenizing coordinate, so the affine columns and both markers are included. -/
theorem bitDegree_three_of_binary_flag {d : ℕ} (I : MatrixInterp d)
    (U W : Submodule ℝ (Fin d → ℝ))
    (fU : ∀ x ∈ U, (leading I .f) *ᵥ x ∈ U)
    (fW : ∀ x ∈ W, (leading I .f) *ᵥ x ∈ W)
    (allU : ∀ x, (leading I .t) *ᵥ x - (leading I .f) *ᵥ x ∈ U)
    (uW : ∀ x ∈ U, (leading I .t) *ᵥ x - (leading I .f) *ᵥ x ∈ W)
    (wEq : ∀ x ∈ W, (leading I .t) *ᵥ x = (leading I .f) *ᵥ x) : BitDegree I 3 := by
  let F := (I.mat .f).mulVecLin
  let E := (I.mat .t - I.mat .f).mulVecLin
  let r := rightMarkerColumn I
  have el (x) : E x (Fin.last d) = 0 := by
    change ((I.mat .t - I.mat .f) *ᵥ x) (Fin.last d) = 0
    simp [Matrix.sub_mulVec,last_mulVec]
  have ef (x) (hx : x (Fin.last d) = 0) :
      firstCoords (E x) = (leading I .t) *ᵥ firstCoords x - (leading I .f) *ᵥ firstCoords x := by
    change firstCoords ((I.mat .t - I.mat .f) *ᵥ x) = _
    rw [Matrix.sub_mulVec,map_sub,first_mulVec I _ hx,first_mulVec I _ hx]
  have inv (S : Submodule ℝ (Fin d → ℝ)) (h : ∀ x ∈ S, (leading I .f) *ᵥ x ∈ S)
      (x) (hx : x ∈ homogeneousLift S) : F x ∈ homogeneousLift S := by
    have hl : x (Fin.last d) = 0 := hx.1
    refine ⟨(last_mulVec I .f x).trans hl,?_⟩
    change firstCoords (I.mat .f *ᵥ x) ∈ S
    rw [first_mulVec I _ hl]
    exact h _ hx.2
  have descend (P Q : Submodule ℝ (Fin d → ℝ))
      (h : ∀ x ∈ P, (leading I .t) *ᵥ x - (leading I .f) *ᵥ x ∈ Q)
      (x) (hx : x ∈ homogeneousLift P) : E x ∈ homogeneousLift Q := by
    exact ⟨el x, show firstCoords (E x) ∈ Q from (ef x hx.1) ▸ h _ hx.2⟩
  have s1 := flag_succ F E r 0 (P := ⊤) (Q := homogeneousLift ⊤) le_top
    (fun x _ => ⟨el x,Submodule.mem_top⟩) (inv ⊤ (fun _ _ => Submodule.mem_top))
  have s2 := flag_succ F E r 1 s1 (descend ⊤ U (fun x _ => allU x)) (inv U fU)
  have s3 := flag_succ F E r 2 s2 (descend U W uW) (inv W fW)
  have s4 := flag_succ F E r 3 s3 (descend W ⊥ (fun x hx => sub_eq_zero.mpr (wEq x hx)))
    (inv ⊥ (by intro x hx; rw [Submodule.mem_bot] at hx; simp [hx]))
  apply (degreeLE_iff_bitDegree I 3).mp
  apply (DifferenceSpace.degreeLE_iff _ _ _ _ _).mpr
  intro x hx
  have h := s4 hx
  have zero : x = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h.1
    · exact congrFun (show firstCoords x = 0 from h.2) j
  rw [zero]
  exact (LinearMap.ker _).zero_mem

/-- In the strict exact-leading residual, incidence of the ambient ternary
kernel with the image plane forces marked bit degree at most three. -/
theorem strict_exact_inner_bitDegree_three (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I)
    (incident : (leading I .d0).mulVecLin.ker ≤
      (leading I .f).mulVecLin.range.map (leading I .d0).mulVecLin) : BitDegree I 3 := by
  let G := leading I
  let U := (G .f).mulVecLin.range
  let W := U.map (G .d0).mulVecLin
  obtain ⟨F,T,A,B,C,dimU,rl,bf,bt,rankA,hF,hT,hA,-,-⟩ := strict_exact_restricted_radix I h00 hw hs rel
  obtain ⟨_,imT,_,_,_,_,_,_,_,_⟩ := strict_exact_common_binary_image I h00 hw hs rel
  have liftW : A.range.map U.subtype = W := hA.map_range
  have inc : A.ker ≤ A.range := by
    apply (Submodule.map_le_map_iff_of_injective U.subtype_injective _ _).mp
    rw [hA.map_ker,liftW]
    exact inf_le_right.trans incident
  have escape : ¬ A.range.map A ≤ A.ker := by
    intro h
    apply leading_two_images_not_le_kernel I h00 .d0 .f
    have le := Submodule.map_mono (f := U.subtype) h
    rw [hA.map_subspace,liftW,hA.map_ker] at le
    exact le.trans inf_le_right
  obtain ⟨down,eq⟩ := ternary_inner_binary_descent dimU rl bf bt rankA inc escape
  have fw := (rl.common_image bf bt).2.2.1
  apply bitDegree_three_of_binary_flag I U W
  · exact fun x _ => LinearMap.mem_range_self _ x
  · intro x hx
    have inv : W.map (G .f).mulVecLin = W := by rw [← liftW, ← hF.map_subspace,fw]
    exact inv.le (Submodule.mem_map_of_mem hx)
  · exact fun x => U.sub_mem (imT.le (LinearMap.mem_range_self _ x)) (LinearMap.mem_range_self _ x)
  · intro x hx
    rw [← liftW]
    let u : U := ⟨x,hx⟩
    exact ⟨T u - F u,down u,by change (T u : Fin 4 → ℝ) - (F u : Fin 4 → ℝ) = _; rw [hT,hF]; rfl⟩
  · rintro x hx
    rw [← liftW] at hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact (hT u).symm.trans ((congrArg Subtype.val (eq u hu)).trans (hF u))

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.bitDegree_three_of_binary_flag
#print axioms LogicUnity.Lanes.AstraC4.strict_exact_inner_bitDegree_three
