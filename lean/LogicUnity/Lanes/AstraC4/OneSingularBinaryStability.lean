import LogicUnity.Lanes.AstraC4.ThreeStateComponentGeometry

/-! Range and kernel of one binary digit when the other digit is regular. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3
open Module

noncomputable section

namespace LinearRadix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {F T A B C : Module.End ℝ V}

/-- Reflecting both digit alphabets preserves the six radix equations. -/
theorem reverse_digits (rel : LinearRadix F T A B C) : LinearRadix T F C B A :=
  ⟨rel.t2, rel.t1, rel.t0, rel.f2, rel.f1, rel.f0⟩

private theorem regular_one_range_data [FiniteDimensional ℝ V]
    (rel : LinearRadix F T A B C) (ht : Function.Bijective T)
    (rank : finrank ℝ F.range = finrank ℝ B.range) :
    A.range.map T = B.range ∧ B.range.map F = A.range ∧
      A.range = F.range ∧ F.ker = B.ker := by
  have ta : A.range.map T = B.range := by
    rw [← LinearMap.range_comp, show T.comp A = B.comp T from rel.t0,
      LinearMap.range_comp_of_range_eq_top B (LinearMap.range_eq_top.mpr ht.2)]
  have fb : B.range.map F = A.range := by
    rw [← LinearMap.range_comp, show F.comp B = A.comp T from rel.f1,
      LinearMap.range_comp_of_range_eq_top A (LinearMap.range_eq_top.mpr ht.2)]
  have ab := (Submodule.equivMapOfInjective T ht.1 A.range).finrank_eq
  rw [ta] at ab
  have ar : A.range = F.range := Submodule.eq_of_le_of_finrank_le
    (fb ▸ LinearMap.map_le_range) (rank.trans ab.symm).le
  have kf : F.ker ≤ B.ker := by
    intro x hx
    apply ht.1
    change T (B x) = T 0
    rw [show T (B x) = C (F x) from LinearMap.congr_fun rel.t1 x,
      show F x = 0 from hx, map_zero, map_zero]
  have bk : F.ker = B.ker := by
    apply Submodule.eq_of_le_of_finrank_le kf
    have nF := F.finrank_range_add_finrank_ker
    have nB := B.finrank_range_add_finrank_ker
    omega
  exact ⟨ta, fb, ar, bk⟩

/-- If binary one is bijective and binary zero has the rank of ternary one,
then the image and kernel of binary zero are complementary. -/
theorem image_ker_compl_of_regular_binary_one [FiniteDimensional ℝ V]
    (rel : LinearRadix F T A B C) (ht : Function.Bijective T)
    (rank : finrank ℝ F.range = finrank ℝ B.range) : IsCompl F.range F.ker := by
  obtain ⟨ta, fb, ar, bk⟩ := rel.regular_one_range_data ht rank
  have bsplit : Disjoint B.range B.ker := by
    rw [← bk]
    apply Submodule.disjoint_ker_of_finrank_le
    rw [fb, ar, rank]
  have adis : Disjoint F.range A.ker := by
    apply Submodule.disjoint_def.mpr
    intro x hx hz
    apply ht.1
    rw [map_zero]
    apply Submodule.disjoint_def.mp bsplit
    · rw [← ta]
      exact ⟨x, ar.symm ▸ hx, rfl⟩
    · change B (T x) = 0
      rw [← show T (A x) = B (T x) from LinearMap.congr_fun rel.t0 x,
        show A x = 0 from hz, map_zero]
  have inj : Function.Injective (A.domRestrict F.range) :=
    LinearMap.injective_domRestrict_iff.mpr (disjoint_iff.mp adis)
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at dim
  have ff : F.range.map F = F.range.map A := by
    calc
      F.range.map F = A.range.map F := by rw [ar]
      _ = F.range.map A := by
        rw [← LinearMap.range_comp, ← LinearMap.range_comp]
        exact congrArg LinearMap.range rel.f0
  apply (Submodule.isCompl_iff_disjoint _ _ F.finrank_range_add_finrank_ker.symm.le).mpr
  apply Submodule.disjoint_ker_of_finrank_le
  rw [ff, dim]

/-- Binary one preserves the range and kernel of binary zero. Ternary zero and
one have those same range and kernel, and ternary two acts onto the range. -/
theorem regular_binary_one_geometry [FiniteDimensional ℝ V]
    (rel : LinearRadix F T A B C) (ht : Function.Bijective T)
    (rank : finrank ℝ F.range = finrank ℝ B.range) :
    A.range = F.range ∧ B.range = F.range ∧ A.ker = F.ker ∧ B.ker = F.ker ∧
      F.range.map T = F.range ∧ F.ker.map T = F.ker ∧
      F.range.map C = F.range ∧ F.ker.map C ≤ F.ker := by
  have split := rel.image_ker_compl_of_regular_binary_one ht rank
  obtain ⟨ta, _, ar, bk⟩ := rel.regular_one_range_data ht rank
  have ak : F.ker ≤ A.ker := by
    intro x hx
    apply Submodule.disjoint_def.mp split.disjoint (A x) (ar ▸ LinearMap.mem_range_self A x)
    change F (A x) = 0
    rw [show F (A x) = A (F x) from LinearMap.congr_fun rel.f0 x,
      show F x = 0 from hx, map_zero]
  have akEq : A.ker = F.ker := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le ak
    have nA := A.finrank_range_add_finrank_ker
    have nF := F.finrank_range_add_finrank_ker
    rw [ar] at nA
    omega
  have br : B.range = F.range := by
    apply Submodule.eq_of_le_of_finrank_le _ rank.le
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, ⟨y, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ F.range ⊔ F.ker by rw [split.sup_eq_top]; trivial)
    rw [map_add, show B k = 0 from bk.le hk, add_zero]
    exact ⟨C y, LinearMap.congr_fun rel.f2 y⟩
  have tp : F.range.map T = F.range := by simpa only [ar, br] using ta
  have tk : F.ker.map T = F.ker := by
    apply Submodule.eq_of_le_of_finrank_le _ (Submodule.equivMapOfInjective T ht.1 F.ker).finrank_eq.le
    rintro _ ⟨x, hx, rfl⟩
    rw [← akEq]
    change A (T x) = 0
    rw [← show F (B x) = A (T x) from LinearMap.congr_fun rel.f1 x,
      show B x = 0 from bk.le hx, map_zero]
  refine ⟨ar, br, akEq, bk.symm, tp, tk, ?_, ?_⟩
  · rw [← LinearMap.range_comp, show C.comp F = T.comp B from rel.t1.symm,
      LinearMap.range_comp, br, tp]
  · rintro _ ⟨x, hx, rfl⟩
    change F (C x) = 0
    rw [show F (C x) = B (F x) from LinearMap.congr_fun rel.f2 x,
      show F x = 0 from hx, map_zero]

end LinearRadix

/-- On the three-state source complement, regular binary zero and singular
binary one force binary one and its square to have rank two. The binary-one
image plane and kernel line are complementary. -/
theorem strict_source_three_state_singular_t_split (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (source : SourceSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det = 0) :
    let T := threeStateDigit I s .t
    finrank ℝ T.range = 2 ∧ finrank ℝ (T * T).range = 2 ∧ IsCompl T.range T.ker := by
  let D := threeStateDigit I s
  let T := D .t
  have rel := componentMinor_linearRadix I o (threeStateEmbedding s) (threeState_class_range I s o hc) hw
  have rt : finrank ℝ T.range = 2 := strict_singular_three_state_rank_two I hw h00 hs s o hc .t trivial ht
  have rb : finrank ℝ (D .d1).range = 2 := strict_source_component_middle_rank_two I hw h00 hs s o source hc
  have split : IsCompl T.range T.ker := rel.reverse_digits.image_ker_compl_of_regular_binary_one
    (threeStateDigit_bijective I s o hc .f hf) (rt.trans rb.symm)
  have inj : Function.Injective (T.domRestrict T.range) :=
    LinearMap.injective_domRestrict_iff.mpr (disjoint_iff.mp split.disjoint)
  have sq := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp] at sq
  exact ⟨rt, sq.trans rt, split⟩

end
end LogicUnity.Lanes.AstraC4
