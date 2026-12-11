import LogicUnity.Lanes.AstraC4.FilteredDifferenceDegree
import LogicUnity.Lanes.AstraC4.TernaryKernel
import LogicUnity.Lanes.AstraC4.TernaryPlaneAction

/-! Binary difference words on a ternary image plane complementary to the kernel line. -/

namespace LogicUnity.Lanes.AstraC4
open Module DifferenceSpace

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {F T A B C : Module.End ℝ V}

/-- A rank-two image complementary to a nonincident kernel line spans the space. -/
theorem three_state_image_ker_compl_of_nonincident (hV : finrank ℝ V = 3) (hA : finrank ℝ A.range = 2)
    (split : ¬ A.ker ≤ A.range) : IsCompl A.range A.ker := by
  have dimL : finrank ℝ A.ker = 1 := by
    have := A.finrank_range_add_finrank_ker
    omega
  have disj : Disjoint A.range A.ker := by
    rw [disjoint_iff]
    by_contra ne
    have eq : A.range ⊓ A.ker = A.ker := Submodule.eq_of_le_of_finrank_le inf_le_right
      (dimL ▸ Submodule.one_le_finrank_iff.mpr ne)
    exact split (eq ▸ inf_le_left)
  refine ⟨disj,codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have dim := A.range.finrank_sup_add_finrank_inf_eq A.ker
  rw [disj.eq_bot, finrank_bot, add_zero, hA, dimL] at dim
  exact dim.trans hV.symm

/-- Two differences kill the ternary image plane even if the binaries disagree on the kernel. -/
theorem three_state_split_two_differences_zero_on_range
    (hV : finrank ℝ V = 3) (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T) (hA : finrank ℝ A.range = 2)
    (split : ¬ A.ker ≤ A.range) (w : List Bool) (hw : 2 ≤ w.count true)
    (x : V) (hx : x ∈ A.range) : word F (T-F) w x = 0 := by
  let W := A.range
  obtain ⟨rB,rC,fW,tW⟩ := rel.common_image bf bt
  have aW : W.map A ≤ W := LinearMap.map_le_range
  have bW : W.map B ≤ W := LinearMap.map_le_range.trans rB.le
  have cW : W.map C ≤ W := LinearMap.map_le_range.trans rC.le
  let f := ternaryRestrict W F fW.le
  let t := ternaryRestrict W T tW.le
  have uf : IsUnit f := (Module.End.isUnit_iff _).mpr
    (ternaryRestrictEquiv W (LinearEquiv.ofBijective F bf) fW).bijective
  have ut : IsUnit t := (Module.End.isUnit_iff _).mpr
    (ternaryRestrictEquiv W (LinearEquiv.ofBijective T bt) tW).bijective
  have ua := ternaryRestrict_isUnit_of_disjoint W aW
    (three_state_image_ker_compl_of_nonincident hV hA split).disjoint
  have zero := (rel.restrict W fW.le tW.le aW bW cW).two_differences_zero_dim_two
    hA uf ut ua w hw
  have eq := word_intertwines f (t-f) F (T-F) W.subtype (fun _ => rfl)
    (fun _ => rfl) w ⟨x,hx⟩
  change word f (t-f) w = 0 at zero
  rw [zero,LinearMap.zero_apply,map_zero] at eq
  exact eq.symm

/-- When the binaries agree on the complementary kernel line, every word with at
least two differences vanishes on the entire three-dimensional space. -/
theorem three_state_split_two_differences_zero
    (hV : finrank ℝ V = 3) (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T) (hA : finrank ℝ A.range = 2)
    (split : ¬ A.ker ≤ A.range) (agree : ∀ x ∈ A.ker, T x = F x)
    (w : List Bool) (hw : 2 ≤ w.count true) : word F (T-F) w = 0 := by
  obtain ⟨_,_,_,fL,_⟩ := ternary_kernel_geometry hV rel bf bt hA
  let f := ternaryRestrict A.ker F fL.le
  have z : word f 0 w = 0 := by
    have member := List.count_pos_iff.mp (by omega : 0 < w.count true)
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨true,member,rfl⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy,u,hu,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ A.range ⊔ A.ker by
      rw [(three_state_image_ker_compl_of_nonincident hV hA split).sup_eq_top]
      trivial)
  have eq := word_intertwines f 0 F (T-F) A.ker.subtype (fun _ => rfl)
    (fun v => by simp [LinearMap.sub_apply,agree v v.property]) w ⟨u,hu⟩
  rw [z,LinearMap.zero_apply,map_zero] at eq
  rw [map_add,three_state_split_two_differences_zero_on_range hV rel bf bt hA split w hw y hy,
    zero_add]
  exact eq.symm

/-- On a split rank-two ternary component, arbitrarily high difference counts
occur exactly when the binary digits disagree on the common kernel line. -/
theorem three_state_split_persistent_iff_kernel_disagreement
    (hV : finrank ℝ V = 3) (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T) (hA : finrank ℝ A.range = 2)
    (split : ¬ A.ker ≤ A.range) :
    (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧ word F (T-F) w ≠ 0) ↔
      ∃ x ∈ A.ker, T x ≠ F x := by
  constructor
  · intro persistent
    by_contra! agree
    obtain ⟨w,hw,hne⟩ := persistent 2
    exact hne (three_state_split_two_differences_zero hV rel bf bt hA split agree w hw)
  · rintro ⟨x,hx,hne⟩ k
    obtain ⟨dimL,_,_,fL,tL,_⟩ := ternary_kernel_geometry hV rel bf bt hA
    let E := T-F
    have eL : A.ker.map E ≤ A.ker := by
      rintro _ ⟨v,hv,rfl⟩
      exact A.ker.sub_mem (tL.le (Submodule.mem_map_of_mem hv)) (fL.le (Submodule.mem_map_of_mem hv))
    let e := ternaryRestrict A.ker E eL
    obtain ⟨μ,hμ,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one dimL e
    have eq : E x = μ • x := congrArg Subtype.val (LinearMap.congr_fun hμ ⟨x,hx⟩)
    have nonzero : E x ≠ 0 := sub_ne_zero.mpr hne
    have scalar_ne : μ ≠ 0 := fun z => nonzero (by rw [eq,z,zero_smul])
    have vector_ne : x ≠ 0 := fun z => nonzero (by rw [z,map_zero])
    have eval (n : ℕ) : (E^n) x = μ^n • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,Module.End.mul_apply,eq,map_smul,ih,pow_succ,smul_smul,mul_comm]
    refine ⟨List.replicate k true,by simp,?_⟩
    change word F E (List.replicate k true) ≠ 0
    rw [show word F E (List.replicate k true) = E^k by simp [word]]
    intro h
    exact smul_ne_zero (pow_ne_zero k scalar_ne) vector_ne
      ((eval k).symm.trans (LinearMap.congr_fun h x))

end
end LogicUnity.Lanes.AstraC4
