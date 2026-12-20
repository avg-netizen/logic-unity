import LogicUnity.CrossRepo.JointPinsCardinalStageMover

/-!
# Marked points are simultaneous core points

An arbitrary label order containing all seeds admits a realization
in which every label is a core point for both relations. The same
conclusion holds in the full ambient limit.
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
variable (b : Basis X) (a : Map X r)
local notation "Y" => hull A X
variable (v : Ready A)

include v
theorem cores (t : Pointed A g) (z : X) :
    Core (mark b t z) ∧ CoreI (mark b t z) := by
  constructor
  · intro x l
    obtain ⟨w,u,y,i,rfl,k⟩ := marked b x z
    have e : mark b t z = column A u (A.point i) := Subtype.ext
      ((congrArg _ k.symm).trans (label t u.1 i).symm)
    rw [e] at l ⊢
    have h : A.point i < y := (strict A u.1).lt_iff_lt.mp l
    have r : Reach (A.point i) y := (A.rows 0 (fun _ => A.point i) (fun _ => y)).mpr
      (seed_core M i _ h)
    exact ((bridge v b u).2 0 (fun _ => A.point i) (fun _ => y)).mp r
  obtain ⟨w,u,_,i,_,k⟩ := marked b (mark b t z) z
  have e : mark b t z = column A u (A.point i) := Subtype.ext
    ((congrArg _ k.symm).trans (label t u.1 i).symm)
  rw [e,coreI_iff_sat]
  intro n
  exact ((bridge v b u).1 _ (fun _ => A.point i)).mpr
    ((A.incl _ (fun _ => A.point i)).mp ((coreI_iff_sat _).mp (seed_core_all M i) n))

theorem ambient (t : Pointed A g) (z : X) :
    Core (mark b t z).val ∧ CoreI (mark b t z).val := by
  obtain ⟨d,e⟩ := cores b v t z
  have j := carrier v b
  constructor
  · intro x h
    obtain ⟨i,l⟩ := RealizePair.seed_cofinal M x
    let y : Y := ⟨s i,basis t b i⟩
    have r : Reach (mark b t z).val y.val :=
      (j.pins 0 (fun _ => mark b t z) (fun _ => y)).mp (d y (h.trans l))
    exact r.lower h.le l.le
  rw [coreI_iff_sat] at e ⊢
  exact fun n => (j.incl _ (fun _ => mark b t z)).mpr (e n)

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.cores
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.ambient
