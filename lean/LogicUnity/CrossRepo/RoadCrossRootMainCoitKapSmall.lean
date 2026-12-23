import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapLevel

/-!
# Any lengths: the subsets of κ are comparable

`subsets_compare`: **for any two structures (L_δ[V], ∈, V), (L_δ'[V'], ∈, V') with ample δ, δ' and one normal measure each, on κ and κ', whose iterates are well-founded, one of the two has
all subsets of min(κ, κ') that the other one has.** There is no hypothesis on the size of δ, δ', so this includes δ, δ' < κ⁺, where the proof of uniqueness by common images does not apply.
Nothing is said here on V and V' for such small lengths.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

section Small
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))

/-- Each stage has the subsets of κ of L_δ[V]. -/
theorem sub_stage {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))] (b : W) {y : ZFSet.{u}} (hy : y ⊆ (place c).toZFSet) :
    y ∈ Lev V (typeLT A) ↔ y ∈ Lev (vv hE H b) (dl hE H b) := by
  obtain ⟨a, -, mn⟩ := (wellFounded_lt (α := W)).has_min univ ⟨b, trivial⟩
  have ab : a ≤ b := not_lt.mp (mn b trivial)
  have m : IsMin a := fun x _ => not_lt.mp (mn x trivial)
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (sub_iff hE H ab (by rw [kp_min hE H m]; exact hy))
  · have := min_empty m
    have e := col_empty hE H (Iio a) ⟨y, h⟩
    rw [← show _ = y from e]; exact ((col hE H (Iio a)).e _).2
  · obtain ⟨x, e, -⟩ := pi_min hE H m le_rfl ⟨y, h⟩
    rw [← show x.1 = y from e]; exact x.2

/-- **The subsets of κ are comparable.** -/
theorem subsets_compare {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) [∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))]
    [∀ a : Stage θ, WellFoundedLT (OI hE' H' (Iio a))] :
    (∀ y, y ⊆ (place c).toZFSet → y ⊆ (place c').toZFSet → y ∈ Lev V (typeLT A) → y ∈ Lev V' (typeLT B)) ∨
      ∀ y, y ⊆ (place c).toZFSet → y ⊆ (place c').toZFSet → y ∈ Lev V' (typeLT B) → y ∈ Lev V (typeLT A) := by
  have cl := agr_club hE H hE' H' r h hA hB
  obtain ⟨⟨l, hl⟩, k, -⟩ := cl.2.2 ⟨0, (isSuccLimit_ord h.le).bot_lt⟩
  obtain ⟨a, rfl⟩ := pl_onto hl
  have lv := levels_at hE H hE' H' a k
  rcases le_total (dl hE H a) (dl hE' H' a) with le | le
  · refine .inl fun y h1 h2 hy => (sub_stage hE' H' a h2).mpr (lev_mono le ?_)
    rw [← lv _ le_rfl le]; exact (sub_stage hE H a h1).mp hy
  · refine .inr fun y h1 h2 hy => (sub_stage hE H a h1).mpr (lev_mono le ?_)
    rw [lv _ le le_rfl]; exact (sub_stage hE' H' a h2).mp hy

end Small
end Stg
end LogicUnity.CrossRepo.MainCoitPart
