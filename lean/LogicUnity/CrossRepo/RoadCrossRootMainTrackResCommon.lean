import LogicUnity.CrossRepo.RoadCrossRootMainTrackResCore
import LogicUnity.CrossRepo.RnCategoricity

/-!
# Track A: what the four families and the patterns of resemblance have in common

* `five`: the four families, and the names of patterns with the action that moves the finite ordinals.
  `five_laws`: all five have the laws of `Frame` and `Split`; the four have `Laws`, the patterns do not.
  `any_ends`: these weaker laws hold with any two linear orders around the critical names.
* `cores_one_map`: Carlson's agreement theorem in the form of `laws_iff`: the core of each hierarchy has exactly one
  map into the core of R₂, among the maps that preserve and reflect order, R₁ and R₂ and whose values are an initial
  segment. `cores_full`: for R₂ itself the map is onto.
* `core_two_maps`: without the condition on initial segments there are at least two such maps of the core into itself.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open Alexander313.Carlson Ordinal
open RnCategoricity

universe u

variable (H : Leveled)

theorem core_pos : (0 : Ordinal.{0}) < coreBound := core_pair.elim fun _ h => h.elim fun _ k => (bot_le : (0 : Ordinal.{0}) ≤ _).trans_lt (k.1.trans k.2.1)

/-- The four families, and the patterns of order two with the words acting on 0, 1, 2, … -/
noncomputable def five : Option Kind → Family.{0}
  | some k => four H k
  | none => moved H core_pos

/-- **The weaker laws hold for all five families.** The full laws hold for the four and fail for the patterns. -/
theorem five_laws : (∀ k, Frame H (five H k) ∧ (five H k).Split) ∧ (∀ k, Laws H (five H (some k))) ∧
    ¬ Laws H (five H none) := by
  refine ⟨?_,four_laws H,?_⟩
  · rintro (_|k)
    · exact ⟨moved_frame H core_pos,moved_split H core_pos⟩
    · exact ((laws_iff_split _).mp (four_laws H k)).1
  · refine core_no_laws (moved_over H core_pos) ⟨fun c x y => ?_,fun i x y => ?_⟩
    · exact (((moved_keeps H core_pos free_zero).1 c x y).1).mpr
    · exact (((moved_keeps H core_pos free_zero).2 i x y).1).mpr

/-- **The weaker laws say nothing about the names that no arrow moves**: any two linear orders can stand below and
above the critical names. -/
theorem any_ends (L U : Type u) [LinearOrder L] [LinearOrder U] :
    Frame H (sand (Line.of L) (critical H) (Line.of U)) ∧ (sand (Line.of L) (critical H) (Line.of U)).Split :=
  ⟨sand_frame _ _ ((laws_iff_frame _).mp (critical_laws H)).1,sand_split _ _ (critical_laws H)⟩

/-! ### Agreement of cores as a statement about one map -/

/-- A map of the core of a hierarchy into the core of R₂ that preserves and reflects order, R₁ and R₂. -/
structure CoreMap {β : Type u} [LinearOrder β] (B : SoundHierarchy β)
    (f : {x : β // CorePointB B x} → Set.Iio coreBound) : Prop where
  mono : StrictMono f
  one : ∀ x y, B.r₁ x.val y.val ↔ R1 (f x).val (f y).val
  two : ∀ x y, B.r₂ x.val y.val ↔ R2 (f x).val (f y).val

/-- **Agreement**: each core has exactly one such map whose values are an initial segment. -/
theorem cores_one_map {β : Type u} [LinearOrder β] (B : SoundHierarchy β) :
    ∃! f, CoreMap B f ∧ ∀ x, ∀ a < f x, ∃ y, f y = a := by
  obtain ⟨e,l,h₁,h₂⟩ := categoricity_orderTwo B
  refine ⟨fun x => ⟨(e x).val,(e x).property.trans_le l⟩,⟨⟨fun x y k => e.strictMono k,h₁,h₂⟩,?_⟩,?_⟩
  · intro x a k
    have k' : a.val < coreHeight B := (show a.val < (e x).val from k).trans (e x).property
    refine ⟨e.symm ⟨a.val,k'⟩,Subtype.ext ?_⟩
    change (e (e.symm ⟨a.val,k'⟩)).val = a.val
    rw [e.apply_symm_apply]
  · rintro f ⟨m,i⟩
    funext x
    have wf : WellFounded ((· < ·) : {x : β // CorePointB B x} → _ → Prop) := InvImage.wf Subtype.val B.wf
    set g : {x : β // CorePointB B x} → Set.Iio coreBound := fun x => ⟨(e x).val,(e x).property.trans_le l⟩ with hg
    have gm : StrictMono g := fun x y k => e.strictMono k
    have gi : ∀ x, ∀ a < g x, ∃ y, g y = a := by
      intro x a k
      have k' : a.val < coreHeight B := (show a.val < (e x).val from k).trans (e x).property
      refine ⟨e.symm ⟨a.val,k'⟩,Subtype.ext ?_⟩
      change (e (e.symm ⟨a.val,k'⟩)).val = a.val
      rw [e.apply_symm_apply]
    change f x = g x
    induction x using wf.induction with
    | h x ih =>
      rcases lt_trichotomy (f x) (g x) with k|k|k
      · obtain ⟨y,hy⟩ := gi x _ k
        have yx : y < x := gm.lt_iff_lt.mp (hy ▸ k)
        have := (ih y yx).trans hy
        exact (yx.ne (m.mono.injective this)).elim
      · exact k
      · obtain ⟨y,hy⟩ := i x _ k
        have yx : y < x := m.mono.lt_iff_lt.mp (hy ▸ k)
        have := (ih y yx).symm.trans hy
        exact (yx.ne (gm.injective this)).elim

/-- For some hierarchy the map is onto, so the core of R₂ is itself one of the cores. -/
theorem cores_full : ∃ (B : SoundHierarchy Ordinal.{0}) (f : _), CoreMap B f ∧ Function.Surjective f := by
  obtain ⟨e,h⟩ := signedHierarchy_of_presentsTwo_full RnWilken313.presents_rows
  exact ⟨signedHierarchy_of_presentsTwo RnWilken313.presents_rows,e,
    ⟨e.strictMono,fun x y => (h x y).1,fun x y => (h x y).2⟩,e.surjective⟩

/-- **Patterns do have moving maps**: besides the identity there is a map of the core into itself that preserves and
reflects order, R₁ and R₂. -/
theorem core_two_maps : ∃ f : Set.Iio coreBound → Set.Iio coreBound, f ≠ id ∧ StrictMono f ∧
    ∀ x y, (R1 (f x).val (f y).val ↔ R1 x.val y.val) ∧ (R2 (f x).val (f y).val ↔ R2 x.val y.val) := by
  have m : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h
  refine ⟨fun x => ⟨shift 0 Nat.succ x.val,shift_lt core_pos x.property⟩,?_,fun x y l => shift_mono m l,
    fun x y => shift_rel free_zero m _ _⟩
  intro h
  have k := congrArg Subtype.val (congrFun h ⟨0,core_pos⟩)
  change shift 0 Nat.succ 0 = 0 at k
  have e := shift_at (β := 0) (f := Nat.succ) 0
  rw [Nat.cast_zero,add_zero,k] at e
  simp at e

end LogicUnity.CrossRepo.MainTrack
