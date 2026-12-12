import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Linear restrictions used for the two ternary-kernel cases. -/

namespace LogicUnity.Lanes.AstraC4
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def ternaryRestrict (S : Submodule ℝ V) (f : Module.End ℝ V)
    (h : S.map f ≤ S) : Module.End ℝ S :=
  f.restrict (fun _ hx => h (Submodule.mem_map_of_mem hx))

@[simp] theorem ternaryRestrict_apply (S : Submodule ℝ V) (f : Module.End ℝ V)
    (h : S.map f ≤ S) (v : S) : (ternaryRestrict S f h v : V) = f v := rfl

theorem ternaryRestrict_range (S : Submodule ℝ V) (f : Module.End ℝ V)
    (h : S.map f ≤ S) : (ternaryRestrict S f h).range.map S.subtype = S.map f := by
  ext v
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact Submodule.mem_map_of_mem x.property
  · rintro ⟨x,hx,rfl⟩
    exact ⟨ternaryRestrict S f h ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩

theorem ternaryRestrict_ker (S : Submodule ℝ V) (f : Module.End ℝ V)
    (h : S.map f ≤ S) : (ternaryRestrict S f h).ker.map S.subtype = S ⊓ f.ker := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property, congrArg Subtype.val (LinearMap.mem_ker.mp hx)⟩
  · rintro ⟨hvS,hvf⟩
    exact ⟨⟨v,hvS⟩,LinearMap.mem_ker.mpr (Subtype.ext hvf),rfl⟩

def ternaryRestrictEquiv (S : Submodule ℝ V) (e : V ≃ₗ[ℝ] V)
    (h : S.map e.toLinearMap = S) : S ≃ₗ[ℝ] S :=
  LinearEquiv.ofBijective (ternaryRestrict S e.toLinearMap h.le) ⟨by
    intro x y he
    exact Subtype.ext (e.injective (congrArg Subtype.val he)), by
    intro y
    have hy : (y : V) ∈ S.map e.toLinearMap := by rw [h]; exact y.property
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

@[simp] theorem ternaryRestrictEquiv_apply (S : Submodule ℝ V) (e : V ≃ₗ[ℝ] V)
    (h : S.map e.toLinearMap = S) (v : S) : (ternaryRestrictEquiv S e h v : V) = e v := rfl

theorem ternary_map_symm_eq (e : V ≃ₗ[ℝ] V) {P Q : Submodule ℝ V}
    (h : P.map e.toLinearMap = Q) : Q.map e.symm.toLinearMap = P := by
  rw [← h, ← Submodule.map_comp]
  have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
  rw [he, Submodule.map_id]

theorem ternary_map_comap (S : Submodule ℝ V) (e : V ≃ₗ[ℝ] V) (h : S.map e.toLinearMap = S)
    {P Q : Submodule ℝ V} (hP : P ≤ S) (he : P.map e.toLinearMap = Q) :
    (P.comap S.subtype).map (ternaryRestrictEquiv S e h).toLinearMap = Q.comap S.subtype := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    change e (x : V) ∈ Q
    rw [← he]
    exact Submodule.mem_map_of_mem hx
  · intro hv
    change (v : V) ∈ Q at hv
    rw [← he] at hv
    obtain ⟨x,hx,he'⟩ := hv
    exact ⟨⟨x,hP hx⟩,hx,Subtype.ext he'⟩

theorem ternary_comap_dim [FiniteDimensional ℝ V] (S : Submodule ℝ V) {P : Submodule ℝ V}
    (hP : P ≤ S) : Module.finrank ℝ (P.comap S.subtype) = Module.finrank ℝ P := by
  have dim := (S.equivSubtypeMap (P.comap S.subtype)).finrank_eq
  rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hP] at dim

theorem ternaryRestrict_isUnit_of_disjoint [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    {f : Module.End ℝ V} (h : S.map f ≤ S) (hd : Disjoint S f.ker) :
    IsUnit (ternaryRestrict S f h) := by
  have hinj : Function.Injective (ternaryRestrict S f h) := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.map_injective_of_injective S.subtype_injective)
    rw [ternaryRestrict_ker, hd.eq_bot, Submodule.map_bot]
  exact (Module.End.isUnit_iff _).mpr ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

end
end LogicUnity.Lanes.AstraC4
