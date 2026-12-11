import LogicUnity.Lanes.AstraC2.Radix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.Lanes.AstraC2 Matrix

noncomputable section

local notation "Block" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

private abbrev blockImage (M : Block) := LinearMap.range M.mulVecLin
private def injectsOn (M : Block) (U : Submodule ℝ V4) :=
  ∀ v ∈ U, M *ᵥ v = 0 → v = 0
private def acts (M : Block) (U : Submodule ℝ V4) := ∀ v ∈ U, M *ᵥ v ∈ U

private theorem product_image_of_rank {M N : Block} (h : (M*N).rank = M.rank) :
    blockImage (M*N) = blockImage M := by
  apply Submodule.eq_of_le_of_finrank_le ?_ h.ge
  rintro v ⟨w,rfl⟩
  exact ⟨N *ᵥ w,by change M *ᵥ N *ᵥ w = (M*N) *ᵥ w; rw [mulVec_mulVec]⟩

private theorem onto_image_of_rank {M N : Block} (h : (M*N).rank = M.rank) :
    ∀ v ∈ blockImage M, ∃ w ∈ blockImage N, M *ᵥ w = v := by
  intro v hv
  rw [← product_image_of_rank h] at hv
  obtain ⟨w,he⟩ := hv
  exact ⟨N *ᵥ w,⟨w,rfl⟩,(mulVec_mulVec w M N).trans he⟩

private theorem into_intertwiner {L B C F : Block} (rel : L*B = C*F) :
    ∀ v ∈ blockImage B, L *ᵥ v ∈ blockImage C := by
  rintro _ ⟨w,rfl⟩
  exact ⟨F *ᵥ w,by
    change C *ᵥ F *ᵥ w = L *ᵥ B *ᵥ w
    rw [mulVec_mulVec,← rel,← mulVec_mulVec]⟩

private theorem image_mul_left_eq {P M N : Block} (h : blockImage M = blockImage N) :
    blockImage (P*M) = blockImage (P*N) := by
  simp only [blockImage,Matrix.mulVecLin_mul,LinearMap.range_comp] at h ⊢
  rw [h]

private theorem cross_rank_le {F T A B C : Block} (rel : RadixRelations F T A B C)
    (sq : (F*F).rank = F.rank) : (T*B).rank ≤ (F*C).rank := by
  have im : blockImage (F*F) = blockImage F := product_image_of_rank sq
  have e : (C*(F*F)).rank = (C*F).rank :=
    congrArg (fun U : Submodule ℝ V4 => Module.finrank ℝ U) (image_mul_left_eq (P:=C) im)
  have w : C*(F*F) = T*B*F := by rw [← Matrix.mul_assoc,← rel.t1]
  have le : (T*B*F).rank ≤ (B*F).rank := by
    rw [Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _
  rw [rel.t1,← e,w,rel.f2]
  exact le

private theorem product_rank_two {M N : Block} (m : M.rank = 3) (n : N.rank = 3) :
    2 ≤ (M*N).rank := by
  let U := blockImage N
  let f := M.mulVecLin.comp U.subtype
  have imageEq : f.range = blockImage (M*N) := by
    simp only [f,blockImage,Matrix.mulVecLin_mul,LinearMap.range_comp,Submodule.range_subtype,U]
  let inc : f.ker →ₗ[ℝ] M.mulVecLin.ker :=
    { toFun := fun v => ⟨v.val.val,v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective inc := by
    intro x y e
    have h : x.val.val = y.val.val := congrArg (fun z : M.mulVecLin.ker => z.val) e
    exact Subtype.ext (Subtype.ext h)
  have le := LinearMap.finrank_le_finrank_of_injective (f:=inc) inj
  have total := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank ℝ M.mulVecLin.ker = Module.finrank ℝ V4 at total
  rw [Module.finrank_fin_fun] at total
  have part := f.finrank_range_add_finrank_ker
  rw [imageEq] at part
  change (M*N).rank + Module.finrank ℝ f.ker = N.rank at part
  omega

private abbrev blockKernel (M : Block) := M.mulVecLin.ker

private theorem rank_nullity (M : Block) :
    M.rank + Module.finrank ℝ (blockKernel M) = 4 := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank ℝ (blockKernel M) =
    Module.finrank ℝ (Fin 4 → ℝ) at h
  simpa using h

private theorem kernel_dim_one {M : Block} (h : M.rank = 3) :
    Module.finrank ℝ (blockKernel M) = 1 := by
  have hn := rank_nullity M
  omega

private theorem kernel_eq_of_le {M N : Block}
    (h : blockKernel M ≤ blockKernel N) (r : M.rank = N.rank) :
    blockKernel M = blockKernel N := by
  apply Submodule.eq_of_le_of_finrank_le h
  have hm := rank_nullity M
  have hn := rank_nullity N
  omega

private theorem kernel_product_of_rank {M N : Block}
    (h : (M*N).rank = N.rank) : blockKernel (M*N) = blockKernel N := by
  symm
  apply kernel_eq_of_le ?_ h.symm
  intro v hv
  change (M*N) *ᵥ v = 0
  rw [← mulVec_mulVec, show N *ᵥ v = 0 from hv, Matrix.mulVec_zero]

private theorem injects_image_of_rank {M N : Block}
    (h : (M*N).rank = N.rank) : injectsOn M (blockImage N) := by
  rintro _ ⟨v,rfl⟩ hz
  have hv : v ∈ blockKernel (M*N) := by
    change (M*N) *ᵥ v = 0
    rw [← mulVec_mulVec]
    exact hz
  exact (kernel_product_of_rank h).le hv

private theorem line_le_of_mem {L U : Submodule ℝ V4}
    (d : Module.finrank ℝ L = 1) {v : V4} (hv : v ∈ L) (nz : v ≠ 0)
    (hu : v ∈ U) : L ≤ U := by
  have span_eq : Submodule.span ℝ {v} = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (by simpa using hv)
    · rw [d, finrank_span_singleton nz]
  rw [← span_eq]
  exact Submodule.span_le.mpr (by simpa using hu)

/-- A rank drop on a subspace meets a one-dimensional kernel in the whole kernel. -/
private theorem kernel_le_image_of_drop {M N : Block}
    (m : M.rank = 3) (drop : (M*N).rank < N.rank) :
    blockKernel M ≤ blockImage N := by
  let U := blockImage N
  let f := M.mulVecLin.comp U.subtype
  have image_eq : f.range = blockImage (M*N) := by
    simp only [f,U,blockImage,Matrix.mulVecLin_mul,LinearMap.range_comp,
      Submodule.range_subtype]
  have total := f.finrank_range_add_finrank_ker
  rw [image_eq] at total
  change (M*N).rank + Module.finrank ℝ f.ker = N.rank at total
  have pos : 0 < Module.finrank ℝ f.ker := by omega
  have nonbot : f.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp pos
  obtain ⟨v,hv,hnz⟩ := f.ker.ne_bot_iff.mp nonbot
  have nz : (v : V4) ≠ 0 := by
    intro hz
    exact hnz (Subtype.ext hz)
  exact line_le_of_mem (kernel_dim_one m) (show (v : V4) ∈ blockKernel M from hv)
    nz v.property

private theorem nonzero_kernel {M : Block} (m : M.rank = 3) :
    ∃ v ∈ blockKernel M, v ≠ 0 := by
  apply (blockKernel M).ne_bot_iff.mp
  exact Submodule.one_le_finrank_iff.mp (by rw [kernel_dim_one m])

private theorem mul_image_mem {M N : Block} {v : V4} (h : v ∈ blockImage N) :
    M *ᵥ v ∈ blockImage (M*N) := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨w,(mulVec_mulVec w M N).symm⟩

private theorem stable_image_preimage {F T : Block}
    (sq : (F*F).rank = F.rank) (kernels : blockKernel F ≤ blockKernel T)
    {v : V4} (hv : v ∈ blockImage T) :
    ∃ u ∈ blockImage F, T *ᵥ u = v := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨u,hu,he⟩ := onto_image_of_rank sq (F *ᵥ x) ⟨x,rfl⟩
  have hk : x-u ∈ blockKernel F := by
    change F *ᵥ (x-u) = 0
    rw [Matrix.mulVec_sub,he,sub_self]
  have ht : T *ᵥ (x-u) = 0 := kernels hk
  rw [Matrix.mulVec_sub,sub_eq_zero] at ht
  exact ⟨u,hu,ht.symm.trans hx⟩

/-- The branch with `rank FC = 2` and `rank TA = 3` is impossible. -/
private theorem not_fc_two_ta_three {F T A B C : Block}
    (rel : RadixRelations F T A B C)
    (rf : F.rank = 3) (rt : T.rank = 3) (ra : A.rank = 3)
    (rb : B.rank = 3) (rc : C.rank = 3) (ff : (F*F).rank = 3)
    (fc : (F*C).rank = 2) (ta : (T*A).rank = 3) : False := by
  have sq : (F*F).rank = F.rank := ff.trans rf.symm
  have finj := injects_image_of_rank sq
  have bt : (B*T).rank = 3 := rel.t0 ▸ ta
  have ti : blockImage T = blockImage B :=
    (product_image_of_rank (ta.trans rt.symm)).symm.trans
      ((congrArg blockImage rel.t0).trans (product_image_of_rank (bt.trans rb.symm)))
  have tb_le := cross_rank_le rel sq
  have tb_drop : (T*B).rank < B.rank := by omega
  have ktW : blockKernel T ≤ blockImage T := by
    rw [ti]
    exact kernel_le_image_of_drop rt tb_drop
  have ka_kt : blockKernel A = blockKernel T :=
    (kernel_product_of_rank (ta.trans ra.symm)).symm.trans
      ((congrArg blockKernel rel.t0).trans (kernel_product_of_rank (bt.trans rt.symm)))
  have fb_drop : (F*B).rank < B.rank := by
    have up := Matrix.rank_mul_le_right F B
    by_contra bad
    have fb : (F*B).rank = 3 := by omega
    have at' : (A*T).rank = T.rank := (rel.f1 ▸ fb).trans rt.symm
    obtain ⟨v,hv,nz⟩ := nonzero_kernel rt
    have av : A *ᵥ v = 0 := ka_kt.ge hv
    exact nz (injects_image_of_rank at' v (ktW hv) av)
  have kfW : blockKernel F ≤ blockImage T := by
    rw [ti]
    exact kernel_le_image_of_drop rf fb_drop
  have kf_ka : blockKernel F ≤ blockKernel A := by
    intro v hv
    have avU : A *ᵥ v ∈ blockImage F := by
      obtain ⟨w,hw⟩ := kfW hv
      rw [← hw]
      exact ⟨B *ᵥ w,by
        change F *ᵥ B *ᵥ w = A *ᵥ T *ᵥ w
        rw [mulVec_mulVec,rel.f1,← mulVec_mulVec]⟩
    apply finj _ avU
    rw [mulVec_mulVec,rel.f0,← mulVec_mulVec,
      show F *ᵥ v = 0 from hv, Matrix.mulVec_zero]
  have kf_eq_ka : blockKernel F = blockKernel A :=
    kernel_eq_of_le kf_ka (rf.trans ra.symm)
  have kf_eq_kt : blockKernel F = blockKernel T := kf_eq_ka.trans ka_kt
  have cf_drop : (C*F).rank < F.rank := by rw [← rel.t1]; omega
  have kcU : blockKernel C ≤ blockImage F := kernel_le_image_of_drop rc cf_drop
  have cu_eq : blockImage (C*F) = blockImage (T*T) :=
    (congrArg blockImage rel.t1).symm.trans (image_mul_left_eq (P:=T) ti.symm)
  have cu_invariant : acts T (blockImage (C*F)) := by
    rw [cu_eq]
    exact into_intertwiner (show T*(T*T) = (T*T)*T by rw [Matrix.mul_assoc])
  obtain ⟨k,hk,knz⟩ := nonzero_kernel rf
  obtain ⟨v,hv,tv⟩ := stable_image_preimage sq kf_eq_kt.le (kfW hk)
  have ckU : C *ᵥ k ∈ blockImage (C*F) := by
    rw [← tv,mulVec_mulVec,← rel.t2,← mulVec_mulVec]
    exact cu_invariant _ (mul_image_mem hv)
  obtain ⟨w,hw⟩ := ckU
  change (C*F) *ᵥ w = C *ᵥ k at hw
  have diff : k-F *ᵥ w ∈ blockKernel C := by
    change C *ᵥ (k-F *ᵥ w) = 0
    rw [Matrix.mulVec_sub,mulVec_mulVec,hw,sub_self]
  have ku : k ∈ blockImage F := by
    have hu := (blockImage F).add_mem (kcU diff) (show F *ᵥ w ∈ blockImage F from ⟨w,rfl⟩)
    simpa using hu
  exact knz (finj k ku hk)

/-- The branch with `rank FC = 3` and `rank TA = 2` is impossible. -/
private theorem not_fc_three_ta_two {F T A B C : Block}
    (rel : RadixRelations F T A B C)
    (rf : F.rank = 3) (rt : T.rank = 3) (ra : A.rank = 3)
    (rb : B.rank = 3) (rc : C.rank = 3) (ff : (F*F).rank = 3)
    (fc : (F*C).rank = 3) (ta : (T*A).rank = 2) : False := by
  have sq : (F*F).rank = F.rank := ff.trans rf.symm
  have finj := injects_image_of_rank sq
  have bf : (B*F).rank = 3 := rel.f2 ▸ fc
  have fi : blockImage F = blockImage B :=
    (product_image_of_rank (fc.trans rf.symm)).symm.trans
      ((congrArg blockImage rel.f2).trans (product_image_of_rank (bf.trans rb.symm)))
  have fbf : (F*B).rank = (F*F).rank :=
    congrArg (fun U : Submodule ℝ V4 => Module.finrank ℝ U)
      (image_mul_left_eq (P:=F) fi.symm)
  have fb : (F*B).rank = 3 := fbf.trans ff
  have at' : (A*T).rank = 3 := rel.f1 ▸ fb
  have ai : blockImage A = blockImage F :=
    (product_image_of_rank (at'.trans ra.symm)).symm.trans
      ((congrArg blockImage rel.f1).symm.trans (product_image_of_rank (fb.trans rf.symm)))
  have kf_ka : blockKernel F ≤ blockKernel A := by
    intro v hv
    apply finj _ (ai.le ⟨v,rfl⟩)
    change F *ᵥ A *ᵥ v = 0
    rw [mulVec_mulVec,rel.f0,← mulVec_mulVec,
      show F *ᵥ v = 0 from hv,Matrix.mulVec_zero]
  have kf_eq_ka : blockKernel F = blockKernel A :=
    kernel_eq_of_le kf_ka (rf.trans ra.symm)
  have kc_kf : blockKernel C = blockKernel F :=
    (kernel_product_of_rank (fc.trans rc.symm)).symm.trans
      ((congrArg blockKernel rel.f2).trans (kernel_product_of_rank (bf.trans rf.symm)))
  have ktU : blockKernel T ≤ blockImage F := by
    rw [← ai]
    exact kernel_le_image_of_drop rt (by omega)
  have tk : ∀ v ∈ blockKernel F, T *ᵥ v ∈ blockKernel F := by
    intro v hv
    apply kc_kf.le
    change C *ᵥ T *ᵥ v = 0
    rw [mulVec_mulVec,← rel.t2,← mulVec_mulVec,
      show C *ᵥ v = 0 from kc_kf.ge hv,Matrix.mulVec_zero]
  obtain ⟨k,hk,nz⟩ := nonzero_kernel rf
  have atk : A *ᵥ T *ᵥ k = 0 := kf_eq_ka.le (tk k hk)
  have tzero : T *ᵥ k = 0 := injects_image_of_rank (at'.trans rt.symm) _ ⟨k,rfl⟩ atk
  exact nz (finj k (ktU tzero) hk)

/-- C-R21 in dimension four: five corank-one exact radix blocks with stable
binary-zero rank have equal mixed ranks. No positivity hypotheses are used. -/
theorem mixed_rank_balance {F T A B C : Block}
    (rel : RadixRelations F T A B C)
    (rf : F.rank = 3) (rt : T.rank = 3) (ra : A.rank = 3)
    (rb : B.rank = 3) (rc : C.rank = 3) (ff : (F*F).rank = 3) :
    (F*C).rank = (T*A).rank := by
  have fc_low := product_rank_two rf rc
  have ta_low := product_rank_two rt ra
  have fc_high := Matrix.rank_mul_le_left F C
  have ta_high := Matrix.rank_mul_le_left T A
  by_contra ne
  have cases : ((F*C).rank = 2 ∧ (T*A).rank = 3) ∨
      ((F*C).rank = 3 ∧ (T*A).rank = 2) := by omega
  rcases cases with ⟨fc,ta⟩ | ⟨fc,ta⟩
  · exact not_fc_two_ta_three rel rf rt ra rb rc ff fc ta
  · exact not_fc_three_ta_two rel rf rt ra rb rc ff fc ta

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.mixed_rank_balance
