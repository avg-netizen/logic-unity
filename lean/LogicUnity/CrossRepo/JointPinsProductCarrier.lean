import LogicUnity.CrossRepo.JointPinsProductConjugacy

/-!
# A carrier with genuine movers at every name

The inclusion into the measured order reflects and preserves every E
row and every first-order formula of the image language. The square
test is intrinsic to the carrier.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
open PairSlots ImageMover
namespace Products
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n d e : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact
variable {A : Set (IterUlt M)} {F : ℕ → IterUlt M → IterUlt M}

variable {a b c : Name}

structure Carrier {X : Type u} [LinearOrder X] [WellFoundedLT X] (A : Set X) : Prop where
  incl : Elementary (Subtype.val : A → X)
  pins : ∀ n (x y : ℕ → A), E n x y ↔ E n (Subtype.val ∘ x) (Subtype.val ∘ y)

structure Realization {X : Type u} [LinearOrder X] [WellFoundedLT X] (p : ℕ → X)
    (g : Name → X → X) : Prop extends Complete p g where
  rows : ∀ a, Mover (g a) (p a.cut)
  elem : ∀ a, Elementary (g a)
  images : ∀ a, MoverI (g a) (p a.cut)

theorem Realization.of_two {X : Type u} [LinearOrder X] [WellFoundedLT X] {p : ℕ → X}
    {g : Name → X → X} (h : Complete p g)
    (w : ∀ a, Mover (g a) (p a.cut)) (u : ∀ a, Elementary (g a)) :
    Realization p g :=
  ⟨h,w,u,fun a => (u a).mover (w a).fix (w a).moves⟩

theorem intrinsic (v : Copy H f) : Realization (v.point ∘ P) (family v.actJ v.actR) := by
  refine Realization.of_two (on_hull v) ?_ ?_
  · rintro (n|n)
    · exact v.moverE (J_strict n) (fun _ l => J_fix l) (J_moves n)
    exact v.moverE (strict n) (fun _ l => early l) (rise n)
  rintro (n|n)
  · exact v.toSeedHull.elementary (J_strict n)
  exact v.toSeedHull.elementary (strict n)

theorem more (v : Copy H f) (x : H) : ∃ y, x < y := by
  obtain ⟨n,l⟩ := v.cofinal x
  exact ⟨_,l⟩

theorem carrier (v : Copy H f) : Carrier (Set.range f) := by
  let e := v.elementary.mono.orderIso f
  have m : ∀ x : Set.range f, ∃ y, x < y := by
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨z,l⟩ := more v y
    exact ⟨_,e.strictMono l⟩
  have eq : (Subtype.val : Set.range f → I) = f ∘ e.symm := by
    funext x
    exact congrArg Subtype.val (e.apply_symm_apply x).symm
  constructor
  · rw [eq]
    exact v.elementary.comp (iso_elementary _ m)
  intro n x y
  rw [eq]
  exact (iso_rows e.symm n x y).trans (v.signs _ _ _)

end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Realization.of_two
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.intrinsic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.carrier
