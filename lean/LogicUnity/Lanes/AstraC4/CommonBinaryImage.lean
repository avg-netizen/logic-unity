import LogicUnity.Lanes.AstraC4.CorankStrict

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

noncomputable section

local notation "Block" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V" => Fin 4 → ℝ
local notation "Space" => Submodule ℝ V
local notation "im" M:arg => LinearMap.range (Matrix.mulVecLin M)
local notation "ker" M:arg => LinearMap.ker (Matrix.mulVecLin M)
local notation "dim" U:arg => Module.finrank ℝ U
local notation:75 M:76 " ▷ " U:76 => Submodule.map (Matrix.mulVecLin M) U

private theorem map_product_space (X Y : Block) (U : Space) :
    X ▷ (Y ▷ U) = (X*Y) ▷ U := by
  rw [Matrix.mulVecLin_mul, Submodule.map_comp]

private theorem intertwine_space {X Y Z W : Block} (h : X*Y = Z*W) (U : Space) :
    X ▷ (Y ▷ U) = Z ▷ (W ▷ U) := by rw [map_product_space,h,← map_product_space]

private theorem product_image (X Y : Block) : im (X*Y) = X ▷ (im Y) := by
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp]

private theorem maps_into_range (X : Block) (U : Space) : X ▷ U ≤ im X :=
  LinearMap.map_le_range

private theorem rank_nullity_on (M : Block) (U : Space) :
    dim (M ▷ U) + dim ((U ⊓ ker M) : Space) = dim U := by
  let f := M.mulVecLin.domRestrict U
  have hk := (U.equivSubtypeMap f.ker).finrank_eq
  have hm : f.ker.map U.subtype = U ⊓ ker M := by
    rw [show f.ker = (ker M).comap U.subtype from LinearMap.ker_domRestrict ..,
      Submodule.map_comap_subtype]
  have hr : f.range = M ▷ U := LinearMap.range_domRestrict ..
  have h := f.finrank_range_add_finrank_ker
  rwa [hr,hk,hm] at h

private theorem dim_kernel_one {M : Block} (h : M.rank = 3) : dim (ker M) = 1 := by
  have h' := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + dim (ker M) = dim V at h'
  rw [Module.finrank_fin_fun] at h'
  omega

private theorem line_eq_of_ne_bot {P L : Space} (d : dim L = 1) (le : P ≤ L) (h : P ≠ ⊥) :
    P = L := Submodule.eq_of_le_of_finrank_le le (d ▸ Submodule.one_le_finrank_iff.mpr h)

private theorem kernel_le_of_drop {M : Block} {U : Space} (m : M.rank = 3)
    (h : dim (M ▷ U) < dim U) : ker M ≤ U := by
  have hn := rank_nullity_on M U
  have pos : 0 < dim ((U ⊓ ker M) : Space) := by omega
  exact (line_eq_of_ne_bot (dim_kernel_one m) inf_le_right
    (Submodule.one_le_finrank_iff.mp pos)) ▸ (inf_le_left : U ⊓ ker M ≤ U)

private theorem stable_binary_decomposition {F : Block} (rf : F.rank = 3)
    (ff : (F*F).rank = 3) : F ▷ (im F) = im F ∧
    Disjoint (im F) (ker F) ∧ im F ⊔ ker F = ⊤ := by
  have rank : dim (F ▷ (im F)) = F.rank := by
    rw [← product_image]
    exact ff.trans rf.symm
  have onto := Submodule.eq_of_le_of_finrank_le (maps_into_range F (im F)) rank.ge
  have disj := Submodule.disjoint_ker_of_finrank_le F.mulVecLin rank.ge
  refine ⟨onto,disj,Submodule.eq_top_of_finrank_eq ?_⟩
  have n := (im F).finrank_sup_add_finrank_inf_eq (ker F)
  rw [disj.eq_bot,finrank_bot,add_zero,dim_kernel_one rf] at n
  change _ = F.rank + 1 at n
  simpa [rf] using n

private theorem radix_subspaces {F T A B C : Block} (rel : RadixRelations F T A B C) :
    A ▷ (im F) ≤ im F ∧ B ▷ (im F) ≤ im F ∧
    A ▷ (ker F) ≤ ker F ∧ C ▷ (ker F) ≤ ker F := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← product_image,← rel.f0,product_image]
    exact maps_into_range F (im A)
  · rw [← product_image,← rel.f2,product_image]
    exact maps_into_range F (im C)
  · rintro _ ⟨k,hk,rfl⟩
    change F *ᵥ A *ᵥ k = 0
    rw [mulVec_mulVec,rel.f0,← mulVec_mulVec,show F *ᵥ k = 0 from hk,Matrix.mulVec_zero]
  · rintro _ ⟨k,hk,rfl⟩
    change F *ᵥ C *ᵥ k = 0
    rw [mulVec_mulVec,rel.f2,← mulVec_mulVec,show F *ᵥ k = 0 from hk,Matrix.mulVec_zero]

private theorem cross_image_data {F T A B C : Block} (rel : RadixRelations F T A B C)
    (rf : F.rank = 3) (rc : C.rank = 3) (ff : (F*F).rank = 3) (fc : (F*C).rank = 2) :
    (T*B).rank = 2 ∧ ker C ≤ im F ∧ C ▷ (ker F) = ker F := by
  obtain ⟨onto,disj,-⟩ := stable_binary_decomposition rf ff
  have calcImage : im (T*B) = T ▷ (im (B*F)) := by
    rw [rel.t1,product_image,← onto,map_product_space,← rel.t1,
      ← map_product_space,← product_image]
  have bound := Submodule.finrank_map_le T.mulVecLin (im (B*F))
  rw [← calcImage,← rel.f2] at bound
  change (T*B).rank ≤ (F*C).rank at bound
  have eq : dim (C ▷ (im F)) = (T*B).rank := by rw [← product_image,← rel.t1]; rfl
  have lower := rank_nullity_on C (im F)
  have le := Submodule.finrank_mono (inf_le_right : im F ⊓ ker C ≤ ker C)
  rw [dim_kernel_one rc] at le
  change _ + _ = F.rank at lower
  have tb : (T*B).rank = 2 := by omega
  have kc := kernel_le_of_drop rc (U := im F) (by change _ < F.rank; omega)
  have cd : Disjoint (ker F) (ker C) := disj.symm.mono_right kc
  have cn := rank_nullity_on C (ker F)
  rw [cd.eq_bot,finrank_bot,add_zero,dim_kernel_one rf] at cn
  exact ⟨tb,kc,Submodule.eq_of_le_of_finrank_le (radix_subspaces rel).2.2.2
    (by rw [cn,dim_kernel_one rf])⟩

/-- In the surviving C-R25 branch the binary blocks have the same image, each
acts onto it, and each ternary block preserves it. The two other mixed ranks
are forced. All spaces are the original four-dimensional real spaces. -/
theorem common_binary_image_of_kernel_action {F T A B C : Block}
    (rel : RadixRelations F T A B C)
    (rf : F.rank = 3) (rt : T.rank = 3) (ra : A.rank = 3) (rc : C.rank = 3)
    (ff : (F*F).rank = 3) (fc : (F*C).rank = 2)
    (ha : ¬ ker F ≤ ker A) :
    im T = im F ∧ F ▷ (im F) = im F ∧ T ▷ (im F) = im F ∧
    A ▷ (im F) ≤ im F ∧ B ▷ (im F) ≤ im F ∧ C ▷ (im F) ≤ im F ∧
    (F*B).rank = 2 ∧ (T*B).rank = 2 ∧ (T*T).rank = 3 := by
  obtain ⟨fu,disj,decomp⟩ := stable_binary_decomposition rf ff
  obtain ⟨au,bu,ak,-⟩ := radix_subspaces rel
  obtain ⟨tb,-,ck⟩ := cross_image_data rel rf rc ff fc
  have ak_eq : A ▷ (ker F) = ker F := line_eq_of_ne_bot (dim_kernel_one rf) ak
    (fun h => ha (LinearMap.le_ker_iff_map.mpr h))
  have kdisj : Disjoint (ker F) (ker A) := by
    apply Submodule.disjoint_ker_of_finrank_le
    rw [ak_eq]
  have atu : A ▷ (im T) ≤ im F := by
    rw [← product_image,← rel.f1,product_image]
    exact maps_into_range F (im B)
  have tu : im T = im F := by
    apply Submodule.eq_of_le_of_finrank_le ?_ (show F.rank ≤ T.rank by omega)
    intro t ht
    obtain ⟨u,hu,k,hk,he⟩ := Submodule.mem_sup.mp (show t ∈ im F ⊔ ker F by simp [decomp])
    have at_mem := atu (Submodule.mem_map_of_mem ht)
    rw [← he,map_add] at at_mem
    have aku : A.mulVecLin k ∈ im F := (im F).add_mem_iff_right
      (au (Submodule.mem_map_of_mem hu)) |>.mp at_mem
    have az := Submodule.disjoint_def.mp disj _ aku (ak (Submodule.mem_map_of_mem hk))
    have kz := Submodule.disjoint_def.mp kdisj _ hk (show k ∈ ker A from az)
    rw [← he,kz,add_zero]
    exact hu
  have cu : C ▷ (im F) ≤ im F := by
    rw [← product_image,← rel.t1,product_image,← tu]
    exact maps_into_range T (im B)
  have tk : T ▷ (ker F) ≤ T ▷ (im F) := by
    calc
      T ▷ (ker F) = C ▷ (T ▷ (ker F)) := by
        conv_lhs => rw [← ck]
        exact intertwine_space rel.t2 _
      _ ≤ C ▷ (im F) := Submodule.map_mono (tu ▸ maps_into_range T _)
      _ = T ▷ (B ▷ (im F)) := by
        conv_lhs => rw [← fu]
        exact intertwine_space rel.t1.symm _
      _ ≤ T ▷ (im F) := Submodule.map_mono bu
  have tonto : T ▷ (im F) = im F := by
    calc
      T ▷ (im F) = T ▷ (im F ⊔ ker F) := by rw [Submodule.map_sup,sup_eq_left.mpr tk]
      _ = im F := by rw [decomp,Submodule.map_top,tu]
  have ranges : im A = (A ▷ (im F)) ⊔ ker F := by
    rw [← ak_eq,← Submodule.map_sup,decomp,Submodule.map_top]
  have n := (A ▷ (im F)).finrank_sup_add_finrank_inf_eq (ker F)
  rw [← ranges,(disj.mono_left au).eq_bot,finrank_bot,add_zero,dim_kernel_one rf] at n
  change A.rank = _ + 1 at n
  have fb : dim (im (F*B)) = 2 := by
    rw [rel.f1,product_image,tu]
    omega
  refine ⟨tu,fu,tonto,au,bu,cu,fb,tb,?_⟩
  change dim (im (T*T)) = 3
  rw [product_image,tu,tonto]
  exact rf


private theorem line_kernel_eq {M N : Block} (rm : M.rank = 3) (rn : N.rank = 3)
    (h : ker M ≤ ker N) : ker M = ker N :=
  Submodule.eq_of_le_of_finrank_le h (by rw [dim_kernel_one rm,dim_kernel_one rn])

private theorem finrank_map_of_disjoint {M : Block} {U : Space} (h : Disjoint U (ker M)) :
    dim (M ▷ U) = dim U := by
  have n := rank_nullity_on M U
  rwa [h.eq_bot,finrank_bot,add_zero] at n

/-- The radix identities force A to act nontrivially on the kernel line of F
in the common mixed-rank-two case of C-R25. -/
theorem radix_kernel_action_nonzero {F T A B C : Block}
    (rel : RadixRelations F T A B C)
    (rf : F.rank = 3) (rt : T.rank = 3) (ra : A.rank = 3)
    (rb : B.rank = 3) (rc : C.rank = 3)
    (ff : (F*F).rank = 3) (fc : (F*C).rank = 2) (ta : (T*A).rank = 2) :
    ¬ ker F ≤ ker A := by
  intro kills
  obtain ⟨fu,disj,decomp⟩ := stable_binary_decomposition rf ff
  obtain ⟨au,bu,-,-⟩ := radix_subspaces rel
  obtain ⟨tb,-,ck⟩ := cross_image_data rel rf rc ff fc
  have ka := line_kernel_eq rf ra kills
  have da : Disjoint (im F) (ker A) := ka ▸ disj
  have au_eq := Submodule.eq_of_le_of_finrank_le au (finrank_map_of_disjoint da).ge
  have ia : im A = im F := by
    rw [← Submodule.map_top,← decomp,Submodule.map_sup,
      LinearMap.le_ker_iff_map.mp kills,sup_bot_eq,au_eq]
  have tdim : dim (T ▷ (im A)) = 2 := by rw [← product_image]; exact ta
  have kt : ker T ≤ im F := by
    rw [← ia]
    apply kernel_le_of_drop rt
    change _ < A.rank
    omega
  have ktb : ker T ≤ im B := by
    apply kernel_le_of_drop rt
    rw [← product_image]
    exact (show (T*B).rank < B.rank by omega)
  have kt_eq : ker T = ker B := by
    apply line_kernel_eq rt rb
    intro x hx
    apply Submodule.disjoint_def.mp disj _ (bu (Submodule.mem_map_of_mem (kt hx)))
    change F *ᵥ B *ᵥ x = 0
    rw [mulVec_mulVec,rel.f1,← mulVec_mulVec,show T *ᵥ x = 0 from hx,Matrix.mulVec_zero]
  have alk : A ▷ (ker T) = ker T := by
    apply Submodule.eq_of_le_of_finrank_le ?_ (finrank_map_of_disjoint (da.mono_left kt)).ge
    rintro _ ⟨x,hx,rfl⟩
    change T *ᵥ A *ᵥ x = 0
    rw [mulVec_mulVec,rel.t0,← mulVec_mulVec,show T *ᵥ x = 0 from hx,Matrix.mulVec_zero]
  have bdim : dim (B ▷ (im F)) = 2 := by
    rw [← product_image,← rel.f2]
    exact fc
  by_cases same : im B = im F
  · -- Here AT has full rank three, so the image of T misses the kernel of F.
    have atonto : A ▷ (im T) = im F := by
      rw [← product_image,← rel.f1,product_image,same,fu]
    have dt : Disjoint (im T) (ker F) := by
      rw [ka]
      apply Submodule.disjoint_ker_of_finrank_le
      rw [atonto]
      change T.rank ≤ F.rank
      omega
    have fk : F ▷ (ker F) = ⊥ := LinearMap.le_ker_iff_map.mp le_rfl
    have bk : B ▷ (ker F) ≤ ker T := by
      apply LinearMap.le_ker_iff_map.mpr
      rw [intertwine_space rel.t1,fk,Submodule.map_bot]
    have fl : F ▷ (ker T) ≤ ker C := by
      apply LinearMap.le_ker_iff_map.mpr
      rw [intertwine_space rel.t1.symm,kt_eq,
        LinearMap.le_ker_iff_map.mp (le_rfl : ker B ≤ ker B),Submodule.map_bot]
    have afl : A ▷ (F ▷ (ker T)) = F ▷ (ker T) := by
      rw [intertwine_space rel.f0.symm,alk]
    have atk : A ▷ (T ▷ (ker F)) ≤ A ▷ (F ▷ (ker T)) := by
      rw [afl,intertwine_space rel.f1.symm]
      exact Submodule.map_mono bk
    have tkle : T ▷ (ker F) ≤ (F ▷ (ker T)) ⊔ ker F := by
      have h := (LinearMap.map_le_map_iff A.mulVecLin).mp atk
      rwa [← ka] at h
    have tk : T ▷ (ker F) ≤ ker F := by
      calc
        T ▷ (ker F) = C ▷ (T ▷ (ker F)) := by
          conv_lhs => rw [← ck]
          exact intertwine_space rel.t2 _
        _ ≤ C ▷ ((F ▷ (ker T)) ⊔ ker F) := Submodule.map_mono tkle
        _ = ker F := by rw [Submodule.map_sup,LinearMap.le_ker_iff_map.mp fl,ck,bot_sup_eq]
    have tz : T ▷ (ker F) = ⊥ := eq_bot_iff.mpr
      ((le_inf (maps_into_range T _) tk).trans dt.eq_bot.le)
    have kfu : ker F ≤ im F := (LinearMap.le_ker_iff_map.mpr tz).trans kt
    have zero := (inf_eq_right.mpr kfu).symm.trans disj.eq_bot
    have kd := dim_kernel_one rf
    rw [zero,finrank_bot] at kd
    contradiction
  · -- On the binary image the square of B has the same rank as B.
    have idmat : F*(F*(B*B)) = A*(B*(F*F)) := by
      calc
        F*(F*(B*B)) = F*((F*B)*B) := by rw [Matrix.mul_assoc]
        _ = F*((A*T)*B) := by rw [rel.f1]
        _ = (F*A)*(T*B) := by simp only [Matrix.mul_assoc]
        _ = (A*F)*(C*F) := by rw [rel.f0,rel.t1]
        _ = A*((F*C)*F) := by simp only [Matrix.mul_assoc]
        _ = A*(B*(F*F)) := by rw [rel.f2,Matrix.mul_assoc]
    have spaces : F ▷ (F ▷ (B ▷ (B ▷ (im F)))) = A ▷ (B ▷ (im F)) := by
      calc
        _ = (F*(F*(B*B))) ▷ (im F) := by simp only [Matrix.mulVecLin_mul,Submodule.map_comp]
        _ = A ▷ (B ▷ (F ▷ (F ▷ (im F)))) := by
          rw [idmat]
          simp only [Matrix.mulVecLin_mul,Submodule.map_comp]
        _ = _ := by rw [fu,fu]
    have dimA := finrank_map_of_disjoint (da.mono_left bu)
    have upper₁ := Submodule.finrank_map_le F.mulVecLin (F ▷ (B ▷ (B ▷ (im F))))
    have upper₂ := Submodule.finrank_map_le F.mulVecLin (B ▷ (B ▷ (im F)))
    rw [spaces,dimA] at upper₁
    have dw : Disjoint (B ▷ (im F)) (ker B) :=
      Submodule.disjoint_ker_of_finrank_le B.mulVecLin (upper₁.trans upper₂)
    have winter : B ▷ (im F) = im B ⊓ im F := by
      apply Submodule.eq_of_le_of_finrank_le (le_inf (maps_into_range B _) bu)
      rw [bdim]
      by_contra! large
      have h₁ : im B ⊓ im F = im B :=
        Submodule.eq_of_le_of_finrank_le inf_le_left (by change B.rank ≤ _; omega)
      have h₂ : im B ⊓ im F = im F :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by change F.rank ≤ _; omega)
      exact same (h₁.symm.trans h₂)
    have lk : ker B ≤ B ▷ (im F) := by rw [winter,← kt_eq]; exact le_inf ktb kt
    have zero := (inf_eq_right.mpr lk).symm.trans dw.eq_bot
    have kd := dim_kernel_one rb
    rw [zero,finrank_bot] at kd
    contradiction

/-- The unconditional common invariant binary image and the remaining exact
mixed and square ranks in the real dimension-four rank-two residual. -/
theorem radix_common_binary_image {F T A B C : Block}
    (rel : RadixRelations F T A B C)
    (rf : F.rank = 3) (rt : T.rank = 3) (ra : A.rank = 3)
    (rb : B.rank = 3) (rc : C.rank = 3)
    (ff : (F*F).rank = 3) (fc : (F*C).rank = 2) (ta : (T*A).rank = 2) :
    im T = im F ∧ F ▷ (im F) = im F ∧ T ▷ (im F) = im F ∧
    A ▷ (im F) ≤ im F ∧ B ▷ (im F) ≤ im F ∧ C ▷ (im F) ≤ im F ∧
    (F*B).rank = 2 ∧ (T*B).rank = 2 ∧ (T*T).rank = 3 :=
  common_binary_image_of_kernel_action rel rf rt ra rc ff fc
    (radix_kernel_action_nonzero rel rf rt ra rb rc ff fc ta)

/-- For a strict exact-leading interpretation the common invariant hyperplane
is the image of the binary-zero block, and both binary blocks map it onto itself. -/
theorem strict_exact_common_binary_image (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    let G := leading I
    let U := im (G .f)
    dim U = 3 ∧ im (G .t) = U ∧ (G .f) ▷ U = U ∧ (G .t) ▷ U = U ∧
    (G .d0) ▷ U ≤ U ∧ (G .d1) ▷ U ≤ U ∧ (G .d2) ▷ U ≤ U ∧
    (G .f * G .d1).rank = 2 ∧ (G .t * G .d1).rank = 2 ∧ (G .t * G .t).rank = 3 := by
  obtain ⟨ranks,fc,ta⟩ := strict_exact_common_rank_two I h00 hw hs rel
  let G := leading I
  change [(G .f).rank,(G .t).rank,(G .d0).rank,(G .d1).rank,(G .d2).rank] = _ at ranks
  simp only [List.cons.injEq,and_true] at ranks
  have sq := strict_square_f_rank I hw h00 hs
  change 3 ≤ ((G .f)^2).rank at sq
  rw [pow_two] at sq
  have up := Matrix.rank_mul_le_left (G .f) (G .f)
  have ff : (G .f * G .f).rank = 3 := by omega
  exact ⟨ranks.1,radix_common_binary_image rel ranks.1 ranks.2.1 ranks.2.2.1
    ranks.2.2.2.1 ranks.2.2.2.2 ff fc ta⟩

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.common_binary_image_of_kernel_action
#print axioms LogicUnity.Lanes.AstraC4.radix_kernel_action_nonzero
#print axioms LogicUnity.Lanes.AstraC4.radix_common_binary_image
#print axioms LogicUnity.Lanes.AstraC4.strict_exact_common_binary_image
