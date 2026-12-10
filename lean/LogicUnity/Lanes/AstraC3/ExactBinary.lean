import LogicUnity.Lanes.AstraC3.PaddedModel
import LogicUnity.Lanes.AstraC3.PadOne
import LogicUnity.Lanes.AstraC3.PadTwo
import LogicUnity.Lanes.AstraC3.PadThree
import LogicUnity.Lanes.AstraC3.Endpoints

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- If both binary digits are invertible, exact radix conversions on the four
original linear states suffice to rule out every strict rule, even if all three
ternary digits have determinant zero. The affine columns need only be weak. -/
theorem no_strict_of_exact_binary (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (hf : (leading I .f).det ≠ 0) (ht : (leading I .t).det ≠ 0)
    (rel : ExactLeading I) : ∀ r, ¬ I.StrictlyOrients r := by
  let F := leading I .f
  let A := leading I .d0
  let K := filtration A
  have tr : F.trace ≠ 0 := by
    have eq : (componentDigit I .f).trace = F.trace := by
      simp [componentDigit,componentPart,Matrix.trace,Matrix.diag,F,returns_refl]
    exact eq ▸ (compressed_f_trace_pos I h00).ne'
  have dec (n : ℕ) : K (n+1) ≤ K n := by
    rintro _ ⟨v,hv,rfl⟩
    exact (ternary_filtration rel hf n).2.2.1 _ hv
  have drop (n : ℕ) (hn : K (n+1) ≠ K n) := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (dec n) hn)
  have d0 : Module.finrank ℝ (K 0) = 4 := by
    change Module.finrank ℝ (⊤ : Submodule ℝ V4) = 4
    simp [V4]
  have pos : 0 < Module.finrank ℝ (K 4) := by
    let c : List (Fin 3) := List.replicate 4 0
    let v : V4 := Pi.single 0 1
    let w := linearWord I (c.map tritSym) *ᵥ v
    have hw' : w ∈ K 4 := trits_into I rel hf ht c v
    have hp : 1 ≤ w 0 := by
      simpa [w,v,linearWord,Matrix.mulVec,dotProduct,Pi.single_apply] using I.eval_first h00 (c.map tritSym)
    have hn : w ≠ 0 := fun z => by rw [z] at hp;norm_num at hp
    haveI : Nontrivial (K 4) := ⟨⟨⟨w,hw'⟩,0,fun eq => hn (congrArg Subtype.val eq)⟩⟩
    exact Module.finrank_pos
  by_cases h0 : K 1 = K 0
  · have ha : A.det ≠ 0 := by
      have sur : Function.Surjective A.mulVecLin := by
        intro v
        have mem : v ∈ K 1 := h0 ▸ Submodule.mem_top
        obtain ⟨w,_,he⟩ := mem
        exact ⟨w,he⟩
      have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A.mulVecLin) rfl).mpr sur
      intro hz
      obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
      exact hv (inj (h.trans (map_zero _).symm))
    have hd := congrArg Matrix.det rel.f1
    rw [Matrix.det_mul,Matrix.det_mul] at hd
    have hb : (leading I .d1).det ≠ 0 := fun z => (mul_ne_zero ha ht) (by rw [← hd,z,mul_zero])
    exact no_strict_of_regular I h00 hw hf hb
  have d1 : Module.finrank ℝ (K 1) < Module.finrank ℝ (K 0) := drop 0 h0
  by_cases h1 : K 2 = K 1
  · exact no_strict_pad1 I hw h00 (model_of_stable I rel hf ht tr 3 1 2 h1 (by change Module.finrank ℝ (K 1) ≤ 3;omega))
  have d2 : Module.finrank ℝ (K 2) < Module.finrank ℝ (K 1) := drop 1 h1
  by_cases h2 : K 3 = K 2
  · exact no_strict_pad2 I hw h00 (model_of_stable I rel hf ht tr 2 2 1 h2 (by change Module.finrank ℝ (K 2) ≤ 2;omega))
  have d3 : Module.finrank ℝ (K 3) < Module.finrank ℝ (K 2) := drop 2 h2
  have h3 : K 4 = K 3 := by
    by_contra h
    have d4 : Module.finrank ℝ (K 4) < Module.finrank ℝ (K 3) := drop 3 h
    omega
  exact no_strict_pad3 I hw h00 (model_of_stable I rel hf ht tr 3 3 0 h3 (by change Module.finrank ℝ (K 3) ≤ 1;omega))

/-- A single strongly connected digit support satisfies the exact-leading hypothesis. -/
theorem no_strict_of_connected_binary (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (hf : (leading I .f).det ≠ 0) (ht : (leading I .t).det ≠ 0)
    (connected : ∀ i j : Fin 4, returnsTo I i j) : ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_exact_binary I h00 hw hf ht
  have eq (s : Sym) : componentDigit I s = leading I s := by
    ext i j
    simp [componentDigit,componentPart,connected]
  simpa only [ExactLeading,eq] using radix_components I hw

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_exact_binary
#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_connected_binary
