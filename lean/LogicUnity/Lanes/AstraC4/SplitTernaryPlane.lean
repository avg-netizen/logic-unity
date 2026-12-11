import LogicUnity.Lanes.AstraC4.RankOneTernaryPlane
import LogicUnity.Lanes.AstraC4.IncidentTernaryPlane

/-! Split binary action on a two-dimensional rank-one ternary component. -/

namespace LogicUnity.Lanes.AstraC4
open Module DifferenceSpace

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem commute_on_line (h : finrank ℝ V = 1) (P Q : Module.End ℝ V) :
    P * Q = Q * P := by
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h P
  apply LinearMap.ext
  intro x
  rw [hc]
  simp [Module.End.mul_apply]

/-- When the kernel and image lines are distinct, the two binary digits
agree on the image, all ternary digits agree, and differences land in the kernel. -/
theorem split_rank_one_ternary_plane {F T A B C : Module.End ℝ V} (hV : finrank ℝ V = 2)
    (rel : LinearRadix F T A B C) (bf : Function.Bijective F) (bt : Function.Bijective T)
    (hA : finrank ℝ A.range = 1) (split : A.ker ≠ A.range) :
    IsCompl A.range A.ker ∧ (∀ x ∈ A.range, T x = F x) ∧ B = A ∧ C = A ∧
      ∀ x, T x - F x ∈ A.ker := by
  let W := A.range
  let L := A.ker
  obtain ⟨hL,kB,kC,fL,tL,rB,rC,fW,tW⟩ := rank_one_ternary_plane_geometry hV rel bf bt hA
  have disj : Disjoint W L := by
    rw [disjoint_iff]
    by_contra hn
    have lower := Submodule.one_le_finrank_iff.mpr hn
    have sameL : W ⊓ L = L := Submodule.eq_of_le_of_finrank_le inf_le_right (hL ▸ lower)
    have sameW : W ⊓ L = W := Submodule.eq_of_le_of_finrank_le inf_le_left (hA ▸ lower)
    exact split (sameL.symm.trans sameW)
  have top : W ⊔ L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := W.finrank_sup_add_finrank_inf_eq L
    change finrank ℝ L = 1 at hL
    change finrank ℝ W = 1 at hA
    rw [disj.eq_bot,finrank_bot,add_zero,hA,hL] at h
    exact h.trans hV.symm
  have aW : W.map A ≤ W := LinearMap.map_le_range
  have bW : W.map B ≤ W := LinearMap.map_le_range.trans rB.le
  have cW : W.map C ≤ W := LinearMap.map_le_range.trans rC.le
  let f := ternaryRestrict W F fW.le
  let t := ternaryRestrict W T tW.le
  let a := ternaryRestrict W A aW
  let b := ternaryRestrict W B bW
  let c := ternaryRestrict W C cW
  have rl : LinearRadix f t a b c := rel.restrict W fW.le tW.le aW bW cW
  have tu : IsUnit t := (Module.End.isUnit_iff _).mpr
    (ternaryRestrictEquiv W (LinearEquiv.ofBijective T bt) tW).bijective
  have au : IsUnit a := ternaryRestrict_isUnit_of_disjoint W aW disj
  have ab : a = b := tu.mul_right_cancel ((commute_on_line hA a t).trans rl.t0)
  have ft : f = t := au.mul_right_cancel (by rw [ab,rl.f1,← ab,commute_on_line hA a t])
  have fu : IsUnit f := ft.symm ▸ tu
  have ac : a = c := fu.mul_left_cancel (by
    calc
      f * a = a * f := commute_on_line hA f a
      _ = b * f := by rw [ab]
      _ = f * c := rl.f2.symm)
  have onW (x) (hx : x ∈ W) : T x = F x :=
    (congrArg Subtype.val (LinearMap.congr_fun ft ⟨x,hx⟩)).symm
  have split_vector (x : V) : ∃ y ∈ W, ∃ z ∈ L, y + z = x :=
    Submodule.mem_sup.mp (show x ∈ W ⊔ L by rw [top]; trivial)
  have ba : B = A := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy,z,hz,rfl⟩ := split_vector x
    have onB : A y = B y := congrArg Subtype.val (LinearMap.congr_fun ab ⟨y,hy⟩)
    have zB : B z = 0 := LinearMap.mem_ker.mp (kB.symm ▸ hz)
    rw [map_add,map_add,← onB,zB,show A z = 0 from hz]
  have ca : C = A := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy,z,hz,rfl⟩ := split_vector x
    have onC : A y = C y := congrArg Subtype.val (LinearMap.congr_fun ac ⟨y,hy⟩)
    have zC : C z = 0 := LinearMap.mem_ker.mp (kC.symm ▸ hz)
    rw [map_add,map_add,← onC,zC,show A z = 0 from hz]
  refine ⟨⟨disj,codisjoint_iff.mpr top⟩,onW,ba,ca,?_⟩
  intro x
  obtain ⟨y,hy,z,hz,rfl⟩ := split_vector x
  have hzF : F z ∈ L := fL.le (Submodule.mem_map_of_mem hz)
  have hzT : T z ∈ L := tL.le (Submodule.mem_map_of_mem hz)
  rw [map_add,map_add,onW y hy,add_sub_add_left_eq_sub]
  exact L.sub_mem hzT hzF

/-- Persistent binary words in a rank-one ternary plane force a split at
the two lines, with unequal binary actions on the common kernel. -/
theorem persistent_rank_one_ternary_plane {F T A B C : Module.End ℝ V}
    (hV : finrank ℝ V = 2) (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T) (hA : finrank ℝ A.range = 1)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧ word F (T-F) w ≠ 0) :
    IsCompl A.range A.ker ∧ (∀ x ∈ A.range, T x = F x) ∧ B = A ∧ C = A ∧
      (∃ x ∈ A.ker, T x ≠ F x) ∧ (T-F).range = A.ker := by
  have split : A.ker ≠ A.range := by
    intro h
    obtain ⟨w,hw,hn⟩ := persistent 2
    exact hn (incident_plane_two_differences_zero rel bf bt hA h w hw)
  obtain ⟨compl,onW,ab,ac,descends⟩ := split_rank_one_ternary_plane hV rel bf bt hA split
  have differ : ∃ x ∈ A.ker, T x ≠ F x := by
    by_contra! onL
    have same : T = F := by
      apply LinearMap.ext
      intro x
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (compl.sup_eq_top ▸ Submodule.mem_top :
        x ∈ A.range ⊔ A.ker)
      rw [map_add,map_add,onW y hy,onL z hz]
    obtain ⟨w,hw,hn⟩ := persistent 1
    apply hn
    have member : true ∈ w := List.count_pos_iff.mp (by omega : 0 < w.count true)
    unfold word
    rw [same, sub_self]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨true,member,rfl⟩
  refine ⟨compl,onW,ab,ac,differ,?_⟩
  have nonzero : (T-F).range ≠ ⊥ := by
    intro he
    obtain ⟨x,_,hx⟩ := differ
    have mem := LinearMap.mem_range_self (T-F) x
    rw [he] at mem
    exact sub_ne_zero.mpr hx ((Submodule.mem_bot ℝ).mp mem)
  have hL := (rank_one_ternary_plane_geometry hV rel bf bt hA).1
  apply Submodule.eq_of_le_of_finrank_le _ (hL ▸ Submodule.one_le_finrank_iff.mpr nonzero)
  rintro _ ⟨x,rfl⟩
  exact descends x

/-- For a rank-one ternary plane, disagreement on the common kernel is
equivalent to arbitrarily large binary difference counts in nonzero words. -/
theorem rank_one_plane_persistent_iff_kernel_disagreement {F T A B C : Module.End ℝ V}
    (hV : finrank ℝ V = 2) (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T) (hA : finrank ℝ A.range = 1) :
    (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧ word F (T-F) w ≠ 0) ↔
      ∃ x ∈ A.ker, T x ≠ F x := by
  constructor
  · intro hp
    exact (persistent_rank_one_ternary_plane hV rel bf bt hA hp).2.2.2.2.1
  · rintro ⟨x,hx,hne⟩ k
    obtain ⟨dimL,_,_,fL,tL,_,_,_,_⟩ := rank_one_ternary_plane_geometry hV rel bf bt hA
    let E := T-F
    have eL : A.ker.map E ≤ A.ker := by
      rintro _ ⟨v,hv,rfl⟩
      exact A.ker.sub_mem (tL ▸ Submodule.mem_map_of_mem hv) (fL ▸ Submodule.mem_map_of_mem hv)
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
    have power : word F E (List.replicate k true) = E^k := by simp [word]
    change word F E (List.replicate k true) ≠ 0
    rw [power]
    intro h
    exact smul_ne_zero (pow_ne_zero k scalar_ne) vector_ne
      ((eval k).symm.trans (LinearMap.congr_fun h x))

end
end LogicUnity.Lanes.AstraC4
