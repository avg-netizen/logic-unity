import LogicUnity.Lanes.AstraC4.TernaryRestriction
import LogicUnity.Lanes.AstraC4.TernaryKernel
import LogicUnity.Lanes.AstraC4.ObservableKernelLine

/-! The common ternary kernel and image in strict exact-leading dimension four. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module
noncomputable section

local notation "State" => Fin 4 → ℝ
local notation "Block" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Space" => Submodule ℝ State
local notation "dim" U:arg => Module.finrank ℝ U
local notation "ker" M:arg => LinearMap.ker (Matrix.mulVecLin M)
local notation:75 M:76 " ▷ " U:76 => Submodule.map (Matrix.mulVecLin M) U

private theorem ker_eq_line {A : Block} {L : Space} (hA : A.rank = 3) (hL : dim L = 1)
    (inc : L ≤ ker A) : ker A = L := by
  symm
  apply Submodule.eq_of_le_of_finrank_le inc
  have e := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + dim (ker A) = dim State at e
  rw [Module.finrank_fin_fun] at e
  omega

private theorem strict_invariant_line_mixed_sign (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) (L : Space) (dl : dim L = 1)
    (fL : (leading I .f) ▷ L = L) (tL : (leading I .t) ▷ L = L)
    (kA : ker (leading I .d0) = L) (kB : ker (leading I .d1) = L) (kC : ker (leading I .d2) = L)
    {v : State} (hv : v ∈ L) (hn : v ≠ 0) : (∃ i, 0 < v i) ∧ ∃ i, v i < 0 := by
  have scale {y : State} (hy : y ∈ L) : ∃ a : ℝ, y = a • v := by
    have hnv : (⟨v,hv⟩ : L) ≠ 0 := fun eq => hn (congrArg Subtype.val eq)
    obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one dl hnv (⟨y,hy⟩ : L)
    exact ⟨a,(congrArg Subtype.val ha).symm⟩
  have annihilate {A : Block} (eq : ker A = L) : A *ᵥ v = 0 := by
    have vm : v ∈ ker A := by rw [eq]; exact hv
    exact vm
  have inv (s : Sym) (hd : IsDigit s) : ∃ a : ℝ, (leading I s) *ᵥ v = a • v := by
    cases s with
    | f => exact scale (fL ▸ Submodule.mem_map_of_mem hv)
    | t => exact scale (tL ▸ Submodule.mem_map_of_mem hv)
    | d0 => exact ⟨0,by simpa using annihilate kA⟩
    | d1 => exact ⟨0,by simpa using annihilate kB⟩
    | d2 => exact ⟨0,by simpa using annihilate kC⟩
    | lmark | rmark => exact hd.elim
  have hf : (leading I .f) *ᵥ v ≠ 0 := by
    have dj := Submodule.disjoint_ker_of_finrank_le (leading I .f).mulVecLin (by rw [fL])
    exact fun hz => hn (Submodule.disjoint_def.mp dj v hv hz)
  constructor
  · by_contra! h
    apply no_nonnegative_invariant_ternary_kernel I hw h00 hs rel (v := -v) (neg_ne_zero.2 hn)
      (fun i => neg_nonneg.mpr (h i))
    · intro s hd
      obtain ⟨a,ha⟩ := inv s hd
      exact ⟨a,by rw [mulVec_neg,ha,smul_neg]⟩
    · simpa only [mulVec_neg,neg_ne_zero] using hf
    · rw [mulVec_neg,annihilate kB,neg_zero]
  · by_contra! h
    exact no_nonnegative_invariant_ternary_kernel I hw h00 hs rel hn h inv hf (annihilate kB)

/-- Two applications of a symbol to another symbol's leading image cannot land
in the kernel of the first symbol. The four-symbol product has positive first entry. -/
theorem leading_two_images_not_le_kernel {d : ℕ} (I : MatrixInterp (d + 1))
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (a b : Sym) :
    let A := leading I a
    let B := leading I b
    ¬ ((B.mulVecLin.range.map A.mulVecLin).map A.mulVecLin ≤ A.mulVecLin.ker) := by
  let A := leading I a
  let B := leading I b
  change ¬ ((B.mulVecLin.range.map A.mulVecLin).map A.mulVecLin ≤ A.mulVecLin.ker)
  intro h
  have hz : A * (A * (A * B)) = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    have hv : B.mulVecLin v ∈ B.mulVecLin.range := LinearMap.mem_range_self _ _
    exact h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv))
  have he : (I.eval [a, a, a, b]).submatrix Fin.castSucc Fin.castSucc = 0 := by
    rw [leading_eval]
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hz
  have hz00 := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => M 0 0) he
  change I.eval [a, a, a, b] 0 0 = 0 at hz00
  exact (not_le_of_gt zero_lt_one) (hz00 ▸ I.eval_first h00 [a, a, a, b])

/-- The strict real four-dimensional exact-leading family carries a common
ternary kernel line and a common ternary image plane inside the binary image.
Every nonzero vector on the kernel line has both signs, and the ternary-zero
digit cannot map the image plane into the kernel line. -/
theorem strict_exact_common_ternary_geometry (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    let G := leading I
    let U := (G .f).mulVecLin.range
    ∃ L W : Space, dim L = 1 ∧ dim W = 2 ∧ L ≤ U ∧ W ≤ U ∧
      ker (G .d0) = L ∧ ker (G .d1) = L ∧ ker (G .d2) = L ∧
      (G .d0) ▷ U = W ∧ (G .d1) ▷ U = W ∧ (G .d2) ▷ U = W ∧
      (G .f) ▷ L = L ∧ (G .t) ▷ L = L ∧ (G .f) ▷ W = W ∧ (G .t) ▷ W = W ∧
      ¬ ((G .d0) ▷ W ≤ L) ∧
      ∀ v ∈ L, v ≠ 0 → (∃ i, 0 < v i) ∧ ∃ i, v i < 0 := by
  let G := leading I
  let U := (G .f).mulVecLin.range
  obtain ⟨F,T,A,B,C,dU,rl,bf,bt,rA,hF,hT,hA,hB,hC⟩ := strict_exact_restricted_radix I h00 hw hs rel
  obtain ⟨dL,kB,kC,fL,tL,wB,wC,fW,tW⟩ := ternary_kernel_geometry dU rl bf bt rA
  let L := A.ker.map U.subtype
  let W := A.range.map U.subtype
  have dl : dim L = 1 := (U.equivSubtypeMap A.ker).finrank_eq.symm.trans dL
  have dw : dim W = 2 := (U.equivSubtypeMap A.range).finrank_eq.symm.trans rA
  have leL : L ≤ U := by simpa [L,Submodule.range_subtype] using (LinearMap.map_le_range (f := U.subtype))
  have leW : W ≤ U := by simpa [W,Submodule.range_subtype] using (LinearMap.map_le_range (f := U.subtype))
  obtain ⟨ranks,-,-⟩ := strict_exact_common_rank_two I h00 hw hs rel
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  have ka : ker (G .d0) = L := ker_eq_line ranks.2.2.1 dl (by
    change A.ker.map U.subtype ≤ _
    rw [hA.map_ker]
    exact inf_le_right)
  have kb : ker (G .d1) = L := ker_eq_line ranks.2.2.2.1 dl (by
    change A.ker.map U.subtype ≤ _
    rw [← kB,hB.map_ker]
    exact inf_le_right)
  have kc : ker (G .d2) = L := ker_eq_line ranks.2.2.2.2 dl (by
    change A.ker.map U.subtype ≤ _
    rw [← kC,hC.map_ker]
    exact inf_le_right)
  have invf : (G .f) ▷ L = L := by rw [← hF.map_subspace, fL]
  have invt : (G .t) ▷ L = L := by rw [← hT.map_subspace, tL]
  have excludes : ¬ ((G .d0) ▷ W ≤ L) := by
    change ¬ ((G .d0) ▷ (A.range.map U.subtype) ≤ L)
    rw [hA.map_range, ← ka]
    exact leading_two_images_not_le_kernel I h00 .d0 .f
  refine ⟨L,W,dl,dw,leL,leW,ka,kb,kc,hA.map_range.symm,?_,?_,invf,invt,?_,?_,excludes,?_⟩
  · rw [← hB.map_range,wB]
  · rw [← hC.map_range,wC]
  · rw [← hF.map_subspace,fW]
  · rw [← hT.map_subspace,tW]
  · exact fun _ hv hn => strict_invariant_line_mixed_sign I h00 hw hs rel L dl invf invt ka kb kc hv hn

end
end LogicUnity.Lanes.AstraC4
