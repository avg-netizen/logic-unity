import LogicUnity.CrossRepo.JointPinsCardinalStageGround

/-!
# Intrinsic truth for fewer than κ labels

The small order embeds into the set of ground indiscernibles.
On the entire union this gives an order isomorphism onto a
witness-closed suborder of the ground order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
variable {f : IterUlt M → Ω} (v : Checks M d H D R)

include v in
theorem small (b : Basis X) (l : #X < #Ω) : Products.Carrier (hull A X) := by
  obtain ⟨f,j,h⟩ := shrink l v.large
  let T := realize v A f j h
  let e := (T.strict b).orderIso T.apply
  have z : Native (Set.range T.apply) := native_range v A b f j h
  have et : Elementary T.apply := z.incl.comp (Products.iso_elementary e higher)
  have rt (n : ℕ) (x y : ℕ → hull A X) :
      E n x y ↔ E n (T.apply ∘ x) (T.apply ∘ y) :=
    (Products.iso_rows e n x y).trans (z.rows n (e ∘ x) (e ∘ y))
  have q (w) (u : Good X w) : T.apply ∘ column A u = sample (f ∘ w) :=
    funext fun x => T.along b u x
  apply carrier_of_columns b
  · intro w u φ x
    have d := et φ (column A u ∘ x)
    rw [←Function.comp_assoc,q] at d
    exact d.symm.trans (v.elementary (good j h u) φ x)
  intro w u n x y
  have d := rt n (column A u ∘ x) (column A u ∘ y)
  rw [←Function.comp_assoc,←Function.comp_assoc,q] at d
  exact (v.pins_at (good j h u) n x y).trans d.symm

theorem inner (h : Products.Carrier (hull A X)) (u : Good X w) :
    Elementary (column A u) :=
  fun φ x => (h.incl φ (column A u ∘ x)).symm.trans (elem A u.1 φ x)

theorem inside (h : Products.Carrier (hull A X)) (u : Good X w) (n : ℕ) (x y : ℕ → H) :
    E n x y ↔ E n (column A u ∘ x) (column A u ∘ y) :=
  (rows A u.1 _ _ _).trans (h.pins n (column A u ∘ x) (column A u ∘ y)).symm

theorem chart_countable (v : H.Countable) (w : ℕ → I) :
    (Set.range (atRow A w)).Countable := by
  haveI := v.to_subtype
  exact Set.countable_range _

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.inner
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.inside
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.chart_countable
