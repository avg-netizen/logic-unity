-- Origin: alexander-open-problems-results, module Alexander313.Carlson.PatternLiftingConstruction; 78 of 216 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.PatternLiftingSecond

/-! # PatternLiftingConstruction

7 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.PatternLiftingConstruction.Data:
`candidate_isPattern`, `candidate_target_sub`, `candidate_source_sub`, `candidate_continuous`.
-/

noncomputable section

namespace Alexander313.Carlson

namespace PatternLiftingConstruction

namespace Data

variable {α : Type*} [LinearOrder α]

variable {P Pplus Q : Str α} {U : Finset α} (D : Data P Pplus Q U)

include D

/-- All eight pure-pattern axioms hold for the explicit candidate. -/
theorem candidate_isPattern : D.candidate.IsPattern where
  le₁ := fun _ hx _ hy hr => D.candidate_le₁ hx hy hr
  sub₂ := fun _ hx _ hy hr => D.candidate_sub₂ hx hy hr
  refl₁ := fun _ hx => D.candidate_refl₁ hx
  refl₂ := fun _ hx => D.candidate_refl₂ hx
  trans₁ := fun _ hx _ hy _ hz hxy hyz => D.candidate_trans₁ hx hy hz hxy hyz
  trans₂ := fun _ hx _ hy _ hz hxy hyz => D.candidate_trans₂ hx hy hz hxy hyz
  convex₁ := fun _ hx _ hy _ hz hxy hyz hxz =>
    D.candidate_convex₁ hx hy hz hxy hyz hxz
  respect₂ := fun _ hx _ hy _ hz hxy hyz hxz hyz' =>
    D.candidate_respect₂ hx hy hz hxy hyz hxz hyz'

theorem candidate_target_sub : Str.IsSub Q D.candidate := by
  refine ⟨fun _ hx => D.target_mem hx, ?_⟩
  intro x hx y hy
  exact ⟨(D.candidate_r₁_target hx hy).symm, (D.candidate_r₂_target hx hy).symm⟩

theorem candidate_source_sub : Str.IsSub Pplus D.candidate := by
  refine ⟨fun _ hx => D.source_mem hx, ?_⟩
  intro x hx y hy
  exact ⟨(D.candidate_r₁_source hx hy).symm, (D.candidate_r₂_source hx hy).symm⟩

theorem up_target_eq_source {x : α} (hx : x ∈ Pplus.U) :
    Str.up Q.U x = Str.up P.U x :=
  D.arithmetic.up_image hx

/-- Passing to the least old target upper bound preserves the first relation. -/
theorem candidate_r₁_up_target {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (hr : D.candidate.r₁ x y) : Q.r₁ (Str.up Q.U x) (Str.up Q.U y) := by
  classical
  by_cases hxQ : x ∈ Q.U
  · rw [Str.up_of_mem hxQ]
    by_cases hyQ : y ∈ Q.U
    · rw [Str.up_of_mem hyQ]
      exact (D.candidate_r₁_target hxQ hyQ).mp hr
    · have hyS := D.source_of_not_target hy hyQ
      rw [D.up_target_eq_source hyS]
      exact ((D.candidate_r₁_from_target hxQ hyQ).mp hr).2
  · have hxS := D.source_of_not_target hx hxQ
    rw [D.up_target_eq_source hxS]
    by_cases hyQ : y ∈ Q.U
    · rw [Str.up_of_mem hyQ]
      exact ((D.candidate_r₁_to_target hxQ hyQ).mp hr).2
    · have hyS := D.source_of_not_target hy hyQ
      rw [D.up_target_eq_source hyS]
      exact D.source_anchor_rel₁ hxS hyS ((D.candidate_r₁_new hxQ hyQ).mp hr)

/-- Passing to the least old target upper bound preserves the second relation. -/
theorem candidate_r₂_up_target {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (hr : D.candidate.r₂ x y) : Q.r₂ (Str.up Q.U x) (Str.up Q.U y) := by
  classical
  by_cases hxQ : x ∈ Q.U
  · rw [Str.up_of_mem hxQ]
    by_cases hyQ : y ∈ Q.U
    · rw [Str.up_of_mem hyQ]
      exact (D.candidate_r₂_target hxQ hyQ).mp hr
    · have hyS := D.source_of_not_target hy hyQ
      rw [D.up_target_eq_source hyS]
      exact D.candidate_r₂_target_anchor hxQ hyS hr
  · have hxS := D.source_of_not_target hx hxQ
    rw [D.up_target_eq_source hxS]
    by_cases hyQ : y ∈ Q.U
    · rw [Str.up_of_mem hyQ]
      exact ((D.candidate_r₂_to_target hxQ hyQ).mp hr).2
    · have hyS := D.source_of_not_target hy hyQ
      rw [D.up_target_eq_source hyS]
      exact D.source_anchor_rel₂ hxS hyS ((D.candidate_r₂_new hxQ hyQ).mp hr)

/-- The constructed extension of the old target is continuous. -/
theorem candidate_continuous : Str.Continuous Q D.candidate := by
  refine ⟨D.candidate_target_sub, D.arithmetic.target_bounded, ?_, ?_⟩
  · intro p x y hx hy hp _ hr
    have hpx := Str.up_spec (D.arithmetic.target_bounded x hx)
    have hpy := Str.up_spec (D.arithmetic.target_bounded y hy)
    refine ⟨Str.up Q.U y, hpy, ?_⟩
    have heq : Str.up Q.U x = p := hpx.unique hp
    simpa only [Str.rel, heq] using D.candidate_r₁_up_target hx hy hr
  · intro p x y hx hy hp _ hr
    have hpx := Str.up_spec (D.arithmetic.target_bounded x hx)
    have hpy := Str.up_spec (D.arithmetic.target_bounded y hy)
    refine ⟨Str.up Q.U y, hpy, ?_⟩
    have heq : Str.up Q.U x = p := hpx.unique hp
    simpa only [Str.rel, heq] using D.candidate_r₂_up_target hx hy hr

end Data

end PatternLiftingConstruction

end Alexander313.Carlson

end
