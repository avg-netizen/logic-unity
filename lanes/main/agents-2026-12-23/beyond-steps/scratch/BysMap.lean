import LogicUnity.CrossRepo.RnCategoricity
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Reflection by maps between iterates

T is a class of increasing maps of the indices that contains the identity and is closed under composition; the maps between iterates are given by such maps. `Rf T x y`: every finite set F of indices below y is
the image under a map τ in T of a set of indices below x, where the members of F below x stay where they are, and the relation `Rf T` itself is kept and reflected. (`rf_iff`: this is a definition by recursion on y.)

* `rfHier`: this is a hierarchy with one sound reflection relation, for every T.
* `rf_core`: **so by the categoricity theorem of the library its core is an initial segment of (ε₀, <, ≤₁)**, with the relation ≤₁ of Carlson. Reflection by maps between iterates has no new patterns.
-/

namespace LogicUnity.CrossRepo.MainBenchBys
open Ordinal Set
open Alexander313.Carlson
open LogicUnity.CrossRepo.RnCategoricity

set_option autoImplicit false
universe u

section
variable (T : Set (Ordinal.{u} → Ordinal.{u}))

/-- One step of the recursion, on the relations below y. -/
def rfStep (y : Ordinal.{u}) (prev : ∀ z, z < y → Ordinal.{u} → Prop) (x : Ordinal.{u}) : Prop :=
  x ≤ y ∧ ∀ F : Finset Ordinal.{u}, (∀ z ∈ F, z < y) → ∃ τ ∈ T, ∃ f : Ordinal.{u} → Ordinal.{u}, (∀ z ∈ F, f z < x ∧ (z < x → f z = z) ∧ τ (f z) = z) ∧
    ∀ a ∈ F, ∀ b ∈ F, (∃ h : b < y, prev b h a) ↔ ∃ h : f b < y, prev (f b) h (f a)

/-- **Reflection by maps in T.** -/
def Rf (x y : Ordinal.{u}) : Prop := Ordinal.lt_wf.fix (C := fun _ => Ordinal.{u} → Prop) (rfStep T) y x

variable {T}

theorem rf_iff {x y : Ordinal.{u}} : Rf T x y ↔ x ≤ y ∧ ∀ F : Finset Ordinal.{u}, (∀ z ∈ F, z < y) → ∃ τ ∈ T, ∃ f : Ordinal.{u} → Ordinal.{u}, (∀ z ∈ F, f z < x ∧ (z < x → f z = z) ∧ τ (f z) = z) ∧
    ∀ a ∈ F, ∀ b ∈ F, Rf T a b ↔ Rf T (f a) (f b) := by
  unfold Rf
  rw [WellFounded.fix_eq]
  refine and_congr_right fun xy => forall₂_congr fun F hF => exists_congr fun τ => and_congr_right fun _ => exists_congr fun f => and_congr_right fun hf => forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
  exact iff_congr ⟨fun ⟨_, h⟩ => h, fun h => ⟨hF b hb, h⟩⟩ ⟨fun ⟨_, h⟩ => h, fun h => ⟨(hf b hb).1.trans_le xy, h⟩⟩

theorem rf_trans (comp : ∀ σ ∈ T, ∀ τ ∈ T, σ ∘ τ ∈ T) {x y z : Ordinal.{u}} (h : Rf T x y) (h' : Rf T y z) : Rf T x z := by
  classical
  obtain ⟨xy, h⟩ := rf_iff.mp h
  obtain ⟨yz, h'⟩ := rf_iff.mp h'
  refine rf_iff.mpr ⟨xy.trans yz, fun F hF => ?_⟩
  obtain ⟨τ, hτ, f, hf, kf⟩ := h' F hF
  obtain ⟨σ, hσ, g, hg, kg⟩ := h (F.image f) fun w hw => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact (hf a ha).1
  have im {a : Ordinal.{u}} (ha : a ∈ F) := Finset.mem_image_of_mem f ha
  refine ⟨τ ∘ σ, comp _ hτ _ hσ, g ∘ f, fun a ha => ⟨(hg _ (im ha)).1, fun l => ?_, ?_⟩, fun a ha b hb => (kf a ha b hb).trans (kg _ (im ha) _ (im hb))⟩
  · have e := (hf a ha).2.1 (l.trans_le xy)
    have := (hg _ (im ha)).2.1 (by rw [e]; exact l)
    exact this.trans e
  · change τ (σ (g (f a))) = a
    rw [(hg _ (im ha)).2.2, (hf a ha).2.2]

/-- **It is a hierarchy with one sound reflection relation**, for every class T of increasing maps with the identity and closed under composition. -/
def rfHier (mono : ∀ τ ∈ T, StrictMono τ) (one : id ∈ T) (comp : ∀ σ ∈ T, ∀ τ ∈ T, σ ∘ τ ∈ T) : SoundHierarchy1 Ordinal.{u} where
  wf := Ordinal.lt_wf
  r₁ := Rf T
  refl₁ _ := rf_iff.mpr ⟨le_rfl, fun _ hF => ⟨id, one, id, fun z hz => ⟨hF z hz, fun _ => rfl, rfl⟩, fun _ _ _ _ => Iff.rfl⟩⟩
  trans₁ h h' := rf_trans comp h h'
  le₁ h := (rf_iff.mp h).1
  convex₁ xy yz h := rf_iff.mpr ⟨xy, fun F hF => (rf_iff.mp h).2 F fun z hz => (hF z hz).trans_le yz⟩
  first {a b} h := by
    intro F hF
    obtain ⟨τ, hτ, f, hf, kf⟩ := (rf_iff.mp h).2 F hF
    exact ⟨f, fun x hx => (hf x hx).1, fun x hx => (hf x hx).2.1, fun x hx y hy l => (mono τ hτ).lt_iff_lt.mp (by rw [(hf x hx).2.2, (hf y hy).2.2]; exact l),
      fun x hx y hy k => (kf x hx y hy).mp k, fun x _ y _ e => congrArg f e⟩

/-- **The core of reflection by maps in T is an initial segment of (ε₀, <, ≤₁).** -/
theorem rf_core (mono : ∀ τ ∈ T, StrictMono τ) (one : id ∈ T) (comp : ∀ σ ∈ T, ∀ τ ∈ T, σ ∘ τ ∈ T) :
    ∃ γ : Ordinal.{0}, γ ≤ epsilon 0 ∧ ∃ e : Subtype (CorePointB (rfHier mono one comp).toOrderTwo) ≃o Set.Iio γ, ∀ x y, Rf T x.1 y.1 ↔ R1Calculator.PureR1.R1 (e x).1 (e y).1 :=
  categoricity_orderOne (rfHier mono one comp)

end

end LogicUnity.CrossRepo.MainBenchBys

#print axioms LogicUnity.CrossRepo.MainBenchBys.rf_core
