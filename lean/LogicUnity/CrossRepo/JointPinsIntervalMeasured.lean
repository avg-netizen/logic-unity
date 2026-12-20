import LogicUnity.CrossRepo.JointPinsIntervalBreak
import LogicUnity.CrossRepo.JointPinsProductMeasured

/-!
# The obstruction survives inside the measured domain

Even allowing arbitrary values outside the carrier cannot repair this
instance. Invariance in both directions puts the proposed value back
inside the carrier, where the first equation determines it uniquely.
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
namespace Intervals
namespace Obstruction
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n d e : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact
variable {A : Set (IterUlt M)} {F : ℕ → IterUlt M → IterUlt M}



variable (v : Copy H f)

theorem unique_old {y : I}
    (t : v.action n y = v.action (n+2) (v.action n (f (v.point (D (n+1)))))) :
    y = f (v.point (Y n)) := by
  rw [v.act_at,v.act_at,←forced,←v.act_at n (Y n)] at t
  have u := (v.returns n y).mp (t.symm ▸ (v.stable n ⟨_,rfl⟩))
  obtain ⟨z,rfl⟩ := u
  rw [v.carry,v.carry] at t
  exact congrArg f ((v.act_mono (strict n)).injective (v.elementary.mono.injective t))

theorem old (n : ℕ) (y z : I)
    (t : v.action n y = v.action (n+2) (v.action n (f (v.point (D (n+1))))))
    (r : z = v.action (n+1) y) (j : z = K (n+3) y) : False := by
  rw [unique_old v t,v.act_at] at r
  rw [unique_old v t,v.shift_at] at j
  exact (separates n).ne (v.point_strict.injective (v.elementary.mono.injective (j.symm.trans r)))

theorem no_global (n : ℕ) :
    ¬ ∃ X Z : I → I, (∀ x, v.action n (X x) = v.action (n+2) (v.action n x)) ∧
      (∀ x, Z (v.action (n+1) x) = v.action (n+1) (X x)) ∧
      (∀ x, Z (K (n+3) x) = K (n+3) (X x)) := by
  rintro ⟨X,Z,t,r,j⟩
  let d := f (v.point (D (n+1)))
  have e : v.action (n+1) d = K (n+3) d := by
    unfold d
    rw [v.act_at,v.shift_at,(PairSlots.split (n+1)).1]
  exact old v n (X d) (Z (K (n+3) d)) (t _) ((congrArg Z e.symm).trans (r _)) (j _)

theorem no_inside (n : ℕ) (X Z : Set.range f → Set.range f)
    (t : ∀ x, v.action n (X x) = v.action (n+2) (v.action n x))
    (r : ∀ x : Set.range f, (Z (⟨v.action (n+1) x,v.stable _ x.property⟩)).val = v.action (n+1) (X x))
    (j : ∀ x : Set.range f, (Z (⟨K (n+3) x,v.shifts (skipAt_mono _) x.property⟩)).val = K (n+3) (X x)) :
    False := by
  let a : Set.range f := ⟨f (v.point (D (n+1))),_,rfl⟩
  have e : (⟨v.action (n+1) a,v.stable _ a.property⟩ : Set.range f) =
      ⟨K (n+3) a,v.shifts (skipAt_mono _) a.property⟩ := by
    apply Subtype.ext
    change v.action (n+1) (f _) = K (n+3) (f _)
    rw [v.act_at,v.shift_at,(PairSlots.split (n+1)).1]
  exact old v n (X a) _ (t a) (r a) ((congrArg (fun x => (Z x).val) e).trans (j a))

end Obstruction

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.unique_old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.no_global
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Obstruction.no_inside
