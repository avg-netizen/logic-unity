import LogicUnity.Lanes.AstraC4.TernarySubspace

namespace LogicUnity.Lanes.AstraC4

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The six exact radix equations for linear endomorphisms, also applicable to
restrictions of the original matrix blocks to a common invariant subspace. -/
structure LinearRadix (F T A B C : Module.End ℝ V) : Prop where
  f0 : F * A = A * F
  f1 : F * B = A * T
  f2 : F * C = B * F
  t0 : T * A = B * T
  t1 : T * B = C * F
  t2 : T * C = C * T

namespace LinearRadix

variable {F T A B C : Module.End ℝ V}

/-- Restricting the five digits to a common invariant subspace preserves all
six exact radix equations. -/
theorem restrict (rel : LinearRadix F T A B C) (S : Submodule ℝ V)
    (hF : S.map F ≤ S) (hT : S.map T ≤ S) (hA : S.map A ≤ S)
    (hB : S.map B ≤ S) (hC : S.map C ≤ S) :
    LinearRadix (ternaryRestrict S F hF) (ternaryRestrict S T hT) (ternaryRestrict S A hA)
      (ternaryRestrict S B hB) (ternaryRestrict S C hC) := by
  constructor <;> apply LinearMap.ext <;> intro v <;> apply Subtype.ext
  · exact LinearMap.congr_fun rel.f0 (v : V)
  · exact LinearMap.congr_fun rel.f1 (v : V)
  · exact LinearMap.congr_fun rel.f2 (v : V)
  · exact LinearMap.congr_fun rel.t0 (v : V)
  · exact LinearMap.congr_fun rel.t1 (v : V)
  · exact LinearMap.congr_fun rel.t2 (v : V)

private theorem map_range_of_radix {X Y Z W : Module.End ℝ V} (h : X * Y = Z * W)
    (hW : Function.Surjective W) : Y.range.map X = Z.range := by
  change X.comp Y = Z.comp W at h
  rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr hW)]

/-- With invertible binary digits, all ternary digits have the same image, and
both binary digits map that image onto itself. -/
theorem common_image (rel : LinearRadix F T A B C) (hf : Function.Bijective F)
    (ht : Function.Bijective T) :
    B.range = A.range ∧ C.range = A.range ∧
    A.range.map F = A.range ∧ A.range.map T = A.range := by
  have fa := map_range_of_radix rel.f0 hf.2
  have fb := map_range_of_radix rel.f1 ht.2
  have fc := map_range_of_radix rel.f2 hf.2
  have ta := map_range_of_radix rel.t0 ht.2
  have cancel := Submodule.map_injective_of_injective hf.1
  have ba := cancel (fb.trans fa.symm)
  exact ⟨ba, cancel (fc.trans (ba.trans fa.symm)), fa, ta.trans ba⟩

private theorem map_ker_of_radix {X Y Z W : Module.End ℝ V} (h : X * Y = Z * W)
    (hX : Function.Injective X) (hW : Function.Surjective W) : Y.ker.map W = Z.ker := by
  change X.comp Y = Z.comp W at h
  rw [← LinearMap.ker_comp_of_ker_eq_bot Y (LinearMap.ker_eq_bot_of_injective hX),
    h, LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective hW]

/-- The binary digits permute the ternary kernels by the two transpositions
`(B C)` and `(A B)`, respectively. -/
theorem kernel_permutations (rel : LinearRadix F T A B C) (hf : Function.Bijective F)
    (ht : Function.Bijective T) :
    A.ker.map F = A.ker ∧ B.ker.map F = C.ker ∧ C.ker.map F = B.ker ∧
    C.ker.map T = C.ker ∧ A.ker.map T = B.ker ∧ B.ker.map T = A.ker :=
  ⟨map_ker_of_radix rel.f0 hf.1 hf.2, map_ker_of_radix rel.t1 ht.1 hf.2,
   map_ker_of_radix rel.f2 hf.1 hf.2, map_ker_of_radix rel.t2 ht.1 ht.2,
   map_ker_of_radix rel.t0 ht.1 ht.2, map_ker_of_radix rel.f1 hf.1 ht.2⟩

/-- Cancelling the unit digits in the six equations forces the binary
translation to intertwine with its square and cube. -/
theorem translation_eq (rel : LinearRadix F T A B C)
    (uf : IsUnit F) (ut : IsUnit T) (ua : IsUnit A)
    {X : Module.End ℝ V} (hx : F * X = T) : X * F = F * X^2 ∧ X * A = A * X^3 := by
  have hb : B = A * X := uf.mul_left_cancel (by rw [rel.f1, ← mul_assoc, rel.f0, mul_assoc, hx])
  have hc : B * X = C := ut.mul_left_cancel (by rw [← mul_assoc, rel.t1, mul_assoc, hx, rel.t2])
  have hc' : C = A * X^2 := by rw [← hc, hb, mul_assoc, pow_two]
  have hxf : X * F = F * X^2 := ua.mul_left_cancel (by
    rw [← mul_assoc, ← hb, ← rel.f2, hc', ← mul_assoc, rel.f0, mul_assoc])
  refine ⟨hxf, uf.mul_left_cancel ?_⟩
  calc
    F * (X * A) = T * A := by rw [← mul_assoc, hx]
    _ = B * T := rel.t0
    _ = A * (X * F) * X := by rw [hb, ← hx]; simp only [mul_assoc]
    _ = F * (A * X^3) := by
      rw [hxf, ← mul_assoc A, ← rel.f0, pow_succ X 2]
      simp only [mul_assoc]

end LinearRadix
end LogicUnity.Lanes.AstraC4
