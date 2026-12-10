import LogicUnity.Lanes.AstraC3.EqualBinaryRanks
import LogicUnity.Lanes.AstraC3.RankRanges

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

theorem product_image_of_rank {M N : Block} (h : (M*N).rank = M.rank) :
    blockImage (M*N) = blockImage M := eq_img (by
  rintro v ⟨w,rfl⟩
  exact ⟨N *ᵥ w,by change M *ᵥ N *ᵥ w = (M*N) *ᵥ w;rw [mulVec_mulVec]⟩) h.ge

theorem onto_image_of_rank {M N : Block} (h : (M*N).rank = M.rank) :
    ∀ v ∈ blockImage M, ∃ w ∈ blockImage N, M *ᵥ w = v := by
  intro v hv
  rw [← product_image_of_rank h] at hv
  obtain ⟨w,he⟩ := hv
  exact ⟨N *ᵥ w,⟨w,rfl⟩,(mulVec_mulVec w M N).trans he⟩

private theorem comp_regular {F T A B C : Block} {U : Submodule ℝ V4}
    (eq : RadixRelations F T A B C) (f : invOn F U) (b : invOn B U)
    (t : acts T U) (a : acts A U) (c : acts C U) : allInv F T A B C U := by
  have it : injectsOn T U := by
    intro v hv hz
    apply b.2 v hv
    apply f.2 _ (b.1 _ hv)
    rw [mulVec_mulVec,eq.f1,← mulVec_mulVec,hz,Matrix.mulVec_zero]
  have inj : Function.Injective (T.mulVecLin.restrict t) := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply bot_unique
    intro v hv
    have h := it v v.property (congrArg Subtype.val (show T.mulVecLin.restrict t v = 0 from hv))
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext h)
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T.mulVecLin.restrict t) rfl).mp inj
  apply allInv_of_three eq f ⟨t,it⟩ ⟨a,?_⟩ b.1 c
  intro v hv hz
  obtain ⟨w,e⟩ := onto ⟨v,hv⟩
  have ev : T *ᵥ (w:V4) = v := congrArg Subtype.val e
  have fb : F *ᵥ B *ᵥ (w:V4) = 0 := by rw [mulVec_mulVec,eq.f1,← mulVec_mulVec,ev,hz]
  have hw := b.2 _ w.property (f.2 _ (b.1 _ w.property) fb)
  rw [← ev,hw,Matrix.mulVec_zero]

/-- If both binary images lie in a common regular space, eventual binary difference
vanishing on the full space follows even when the whole matrices are singular. -/
theorem four_of_binary_image {F T A B C : Block} (eq : RadixRelations F T A B C)
    (U : Submodule ℝ V4) (reg : allInv F T A B C U) (tr : F.trace ≠ 0)
    (intoF : blockImage F ≤ U) (intoT : blockImage T ≤ U) :
    let D := fun k : ℕ => F^k * (T-F)
    ∀ a b c d, D a * D b * D c * D d = 0 := by
  obtain ⟨uf,ut,ua,ub,uc⟩ := reg
  obtain ⟨f,X,hx,un,_,af,at'⟩ := regular_witness eq U uf.1 ut.1 ua.1 ub.1 uc.1 uf.2 ut.2 ua.2 tr
  let D := fun k : ℕ => F^k * (T-F)
  let d := fun k : ℕ => f^k * (f*X-f)
  have fp (k : ℕ) (v) (hv : v ∈ U) : F^k *ᵥ v ∈ U ∧ f^k *ᵥ v = F^k *ᵥ v := by
    induction k with
    | zero => simp [hv]
    | succ k ih =>
      rw [pow_succ',pow_succ' f,← mulVec_mulVec,← mulVec_mulVec]
      exact ⟨uf.1 _ ih.1,by rw [ih.2];exact af _ ih.1⟩
  have into (k : ℕ) (v) : D k *ᵥ v ∈ U := by
    rw [show D k = _ from rfl,← mulVec_mulVec,Matrix.sub_mulVec]
    exact (fp k _ (U.sub_mem (intoT ⟨v,rfl⟩) (intoF ⟨v,rfl⟩))).1
  have agree (k : ℕ) (v) (hv : v ∈ U) : d k *ᵥ v = D k *ᵥ v := by
    simp only [D,d,← mulVec_mulVec,Matrix.sub_mulVec,af _ hv]
    rw [show f *ᵥ X *ᵥ v = T *ᵥ v from (mulVec_mulVec ..).trans (at' _ hv)]
    exact (fp k _ (U.sub_mem (ut.1 _ hv) (uf.1 _ hv))).2
  have kill (i j k l : ℕ) (v) (hv : v ∈ U) : (D i * D j * D k * D l) *ᵥ v = 0 := by
    have e := congrArg (fun M : Block => M *ᵥ v) (unipotent_four un hx i j k l)
    change (d i * d j * d k * d l) *ᵥ v = 0 *ᵥ v at e
    simp only [← mulVec_mulVec,Matrix.zero_mulVec] at e ⊢
    rwa [agree l _ hv,agree k _ (into l _),agree j _ (into k _),agree i _ (into j _)] at e
  apply four_of_sixteen D
  intro a b c d e f g h i j k l m n o p
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,Matrix.zero_mulVec]
  have intoLast : (D m * D n * D o * D p) *ᵥ v ∈ U := by
    simp only [← mulVec_mulVec];apply into
  rw [kill i j k l _ intoLast,Matrix.mulVec_zero,Matrix.mulVec_zero]

theorem mixed_rank_four {F T A B C : Block} (eq : RadixRelations F T A B C)
    (rF : F.rank = 3) (rT : T.rank = 3) (rB : B.rank = 3)
    (rFC : (F*C).rank = 3) (rTA : (T*A).rank = 3) (rFB : (F*B).rank = 3) (tr : F.trace ≠ 0) :
    let D := fun k : ℕ => F^k * (T-F)
    ∀ a b c d, D a * D b * D c * D d = 0 := by
  have bf : (B*F).rank = 3 := eq.f2 ▸ rFC
  have bt : (B*T).rank = 3 := eq.t0 ▸ rTA
  have fi : blockImage F = blockImage B := (product_image_of_rank (rFC.trans rF.symm)).symm.trans
    ((congrArg blockImage eq.f2).trans (product_image_of_rank (bf.trans rB.symm)))
  have ti : blockImage T = blockImage B := (product_image_of_rank (rTA.trans rT.symm)).symm.trans
    ((congrArg blockImage eq.t0).trans (product_image_of_rank (bt.trans rB.symm)))
  let U := blockImage B
  have f : acts F U := fun v _ => fi.le ⟨v,rfl⟩
  have t : acts T U := fun v _ => ti.le ⟨v,rfl⟩
  have b : acts B U := fun v _ => ⟨v,rfl⟩
  have ontoF := onto_image_of_rank (rFB.trans rF.symm)
  have ontoB := onto_image_of_rank (bf.trans rB.symm)
  rw [fi] at ontoF ontoB
  have a := into_intertwiner eq.f0.symm
  have c := into_intertwiner eq.t2.symm
  rw [fi] at a
  rw [ti] at c
  exact four_of_binary_image eq U (comp_regular eq (inv_of_onto f ontoF) (inv_of_onto b ontoB) t a c)
    tr fi.le ti.le

/-- An explicit test using ranks of compressed two-digit products, in either radix orientation. -/
theorem no_strict_of_mixed_ranks (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (data : let G := componentDigit I
            (G .f).rank = 3 ∧ (G .t).rank = 3 ∧ (G .d1).rank = 3 ∧
            (G .f * G .d2).rank = 3 ∧ (G .t * G .d0).rank = 3 ∧
            ((G .f * G .d1).rank = 3 ∨ (G .t * G .d1).rank = 3)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  obtain ⟨f,t,b,fc,ta,fb|tb⟩ := data
  · have q := mixed_rank_four (radix_components I hw) f t b fc ta fb (compressed_f_trace_pos I h00).ne'
    apply Moments4.no_strict_of_bitDegree4 I hw h00
    intro m hm
    simp [MatrixInterp.coef, five_differences_of_four I (lift_four_differences I q) m hm]
  · let G := componentDigit I
    have rel := radix_components I hw
    have rev : RadixRelations (G .t) (G .f) (G .d2) (G .d1) (G .d0) :=
      ⟨rel.t2,rel.t1,rel.t0,rel.f2,rel.f1,rel.f0⟩
    have q := swap_four _ _ (mixed_rank_four rev t f b ta fc tb (compressed_digit_trace_pos I .t h00).ne')
    apply Moments4.no_strict_of_bitDegree4 I hw h00
    intro m hm
    simp [MatrixInterp.coef, five_differences_of_four I (lift_four_differences I q) m hm]

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.four_of_binary_image
#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_mixed_ranks
