import LogicUnity.CrossRepo.RnCarlson2001Sec6Amalgamation
import LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence
import LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms

/-! Two records that theorems of ours take as hypotheses have no instance, for reasons of statement:

* `sec5_empty`: `Sec5CoreInterface R G` (Carlson 2001, section 5) is contradictory for all `R` and `G`. Its field
  `has_max` speaks of all covered sets, and the empty set is covered.
* `thm44_empty`: `Thm44Context` (Carlson 2016, part II, Theorem 4.4) is contradictory. Its field
  `succ_eq_of_mem_not_add` has `JBar` where the half-open `J` is meant, so it fails at the right end.

So the theorems with these records say nothing as they stand. This is about our records, not about the published theorems.

* `gen_nonempty`: `GenTheory R`, the other record of the first module, is consistent.
* `relIso_nonempty`: `RelIsoStructure` (Carlson-Wilken 2012) is consistent; the instance here is trivial (empty core). -/
namespace LogicUnity.CrossRepo.RoadEmptyHypotheses

open Ordinal

section Sec5
open RnCarlson2001Sec6Amalgamation

theorem sec5_empty {R : ℕ → Ordinal.{0} → Ordinal.{0} → Prop} {G : GenTheory R} (S5 : Sec5CoreInterface R G) : False := by
  have cov : IsCovered R ∅ := ⟨{
    toFun := fun x => x
    mapsTo := fun _ h => h.elim
    strictMonoOn := fun _ h => h.elim
    map_zero := fun h => h.elim
    map_add := fun _ h => h.elim
    map_lt1 := fun _ h => h.elim }⟩
  obtain ⟨m, hm⟩ := S5.has_max cov
  exact hm.1

/-- The other record of that module is consistent, by equality as generation, when `R 1` respects ≤. -/
theorem gen_nonempty {R : ℕ → Ordinal.{0} → Ordinal.{0} → Prop}
    (rs : ∀ a b c, a ≤ b → b ≤ c → R 1 a c → R 1 a b) : Nonempty (GenTheory R) := ⟨{
  Generates := fun P Q => P = Q
  gen_refl := fun _ => rfl
  gen_subset := fun h => h.subset
  gen_trans := fun h k => h.trans k
  gen_sub_of_gen := fun h k e => h.antisymm (e ▸ k)
  gen_correct := by rintro P Q rfl; exact ⟨subset_rfl, fun a _ b hb _ h => ⟨b, hb, le_rfl, h⟩⟩
  gen_closed := by rintro P Q rfl; simp only [IsClosedIn]; grind
  gen_lt1_to_max := by
    rintro P Q m a b rfl _ ha _ hb h
    exact ⟨ha, rs a m b ha.2 hb.le h⟩
  gen_image_iso := by
    rintro P Q Q' e h - rfl
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact e.mapsTo x hx
    · intro hy; obtain ⟨x, hx, e⟩ := h y hy; exact ⟨x, hx, e⟩
  gen_initSeg := by rintro P Q b _ rfl; rfl }⟩

end Sec5

section Thm44
open RnCarlsonPart2SecondRecurrence

theorem thm44_empty (C : Thm44Context) : False := by
  have small : ((0 + 1 : Ordinal.{0}) : WithTop Ordinal.{0}) < C.θ₂ := by
    rcases C.θ₂_inf_or_addIndec with h | ⟨θ, h, hω, -⟩
    · rw [h]; exact WithTop.coe_lt_top _
    · rw [h]; refine WithTop.coe_lt_coe.2 ?_
      rw [zero_add]
      exact (Ordinal.one_lt_omega0.trans_le hω).trans (lt_add_of_pos_right θ zero_lt_one)
  obtain ⟨δ, hδ⟩ := C.ν_succ_eq small
  have step : 0 < C.κ_α C.α * (δ + 1) := mul_pos C.κ_α_pos (by simp)
  have mem : C.ν 0 + C.κ_α C.α * (δ + 1) ∈ C.JBar 0 :=
    (C.JBar_mem_succ_iff small).2 ⟨le_self_add, hδ.ge⟩
  have out : C.ν 0 + C.κ_α C.α * (δ + 1) + C.κ_α C.α ∉ C.J 0 := fun h => by
    have := ((C.J_mem_succ_iff small).1 h).2
    rw [hδ] at this
    exact absurd this (not_lt.2 le_self_add)
  have eq := C.succ_eq_of_mem_not_add small mem out
  rw [hδ, mul_add_one _ (δ + 1), ← add_assoc] at eq
  exact absurd eq (ne_of_lt (lt_add_of_pos_right _ C.κ_α_pos))

end Thm44

section RelIso
open RnCarlsonWilken2012NormalForms

theorem relIso_nonempty : Nonempty RelIsoStructure := ⟨{
  r1 := fun _ _ => False
  core := ∅
  core_down := fun h => h.elim
  r1_lt := fun h => h.elim
  r1_trans := fun h => h.elim
  r1_respects := fun _ _ h => h.elim
  r1_indec := fun h => h.elim
  r1_limit_indec := fun h => h.elim
  lh := fun a => a
  le_lh := fun _ => le_rfl
  lh_mem_core := fun h => h
  r1_or_eq_lh := fun _ => Or.inl rfl
  lh_max := fun _ h => h.elim
  isIso := fun _ => False
  isIso_closed := fun h => h.elim
  isIso_sub_core := fun h => h.elim
  core_mem_iso := fun h => h.elim
  isIso_union := fun h => h.elim
  isIso_pw_min := fun h => h.elim
  cover_ext := fun h => h.elim
  iso_lh_mem := fun h => h.elim
  iso_r1_mem := fun h => h.elim
  r1_succ_of_limit_indec := fun h => h.elim
  isAlphaIso := fun _ _ => False
  alphaIso_closed := fun h => h.elim
  alphaIso_ge := fun h => h.elim
  alphaIso_sub_core := fun h => h.elim
  alphaIso_zero_iff := fun _ => Iff.rfl
  alphaIso_restrict := fun h => h.elim
  alphaIso_union := fun h => h.elim
  exists_alphaIso_mem := fun h => h.elim
  alphaIso_lh_mem := fun h => h.elim
  alphaIso_r1_mem := fun h => h.elim
  alphaIso_union_iff := fun _ _ _ _ _ _ => ⟨fun h => h.elim, fun h => h.1⟩
  alphaIso_of_min_block := fun _ _ _ _ => ⟨fun h => h.elim, fun h => h.2⟩
  alphaIso_hereditary := fun _ _ _ h => h.elim }⟩

end RelIso

end LogicUnity.CrossRepo.RoadEmptyHypotheses

#print axioms LogicUnity.CrossRepo.RoadEmptyHypotheses.sec5_empty
#print axioms LogicUnity.CrossRepo.RoadEmptyHypotheses.thm44_empty
#print axioms LogicUnity.CrossRepo.RoadEmptyHypotheses.gen_nonempty
#print axioms LogicUnity.CrossRepo.RoadEmptyHypotheses.relIso_nonempty
