import LogicUnity.CrossRepo.JointPinsCardinalStageSigned

/-!
# Strict order maps with arbitrary critical point and cofinal orbit

The first seed can be passed even from a point below it. At index
zero, replace each ground value by its corresponding value in the
tail above the current zeroth coordinate. Compose this operation with
the usual shift, and fix the desired initial segment.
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
variable {H : Set (IterUlt M)} {D : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)


variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

open RealizePair (LocallyFinite)

variable {S : Set ℕ}
open RealizeRestriction (TotalMap peel eventual_id)

variable {B : EmbeddingAlgebra.{u,v} X} {z : B.A}

namespace Ambient
local notation "All" => (Set.univ : Set I)
local notation "Whole" => hull A All


noncomputable def tail (M : NormalMeasure Ω) (a x : Ω) : Ω :=
  ((Classical.choice (enumerate (M.tail a))) x).val

theorem tail_strict (M : NormalMeasure Ω) (a : Ω) : StrictMono (tail M a) :=
  fun _ _ l => (Classical.choice (enumerate (M.tail a))).strictMono l

theorem tail_high (M : NormalMeasure Ω) (a x : Ω) : a < tail M a x :=
  ((Classical.choice (enumerate (M.tail a))) x).property

noncomputable def above (x : I) : I :=
  ofFn M ((rep x).arity+1) (nonempty_of_normalMeasure M).some
    (fun w => tail M (w 0) (val x w))

theorem read_above (x : I) :
    AE M {w | val (above x) w = tail M (w 0) (val x w)} := by
  apply val_ofFn
  intro w z e
  exact congrArg₂ (tail M) (e 0 (Nat.zero_lt_succ _))
    (val_congr x (fun i l => e _ (Nat.lt_succ_of_lt l)))

theorem strict_above (M : NormalMeasure Ω) :
    StrictMono (above : IterUlt M → IterUlt M) := by
  intro x y l
  apply (lt_iff_ae _ _).mpr
  refine (((read_above x).inter (read_above y)).inter ((lt_iff_ae _ _).mp l)).mono ?_
  rintro w ⟨⟨p,q⟩,m⟩
  exact p.trans_lt ((tail_strict _ _ m).trans_eq (Eq.symm q))

theorem high (x : I) : s 0 < above x := by
  apply (lt_iff_ae _ _).mpr
  exact ((val_seed 0).inter (read_above x)).mono fun w l =>
    Eq.trans_lt l.1 ((tail_high M _ _).trans_eq (Eq.symm l.2))

noncomputable def jump (x y : I) : I := if y < x then y else above (up M y)

theorem low (x y : I) (e : y < x) : jump x y = y := if_pos e

theorem rest (x y : I) (e : x ≤ y) : jump x y = above (up M y) := if_neg (not_lt.mpr e)

theorem strict_jump (x : I) : StrictMono (jump x) := by
  intro y z h
  by_cases e : z < x
  · rw [low x _ e,low x _ (h.trans e)]
    exact h
  rw [rest _ _ (not_lt.mp e)]
  by_cases f : y < x
  · rw [low _ _ f]
    exact h.trans_le ((up_strict.le_apply).trans (strict_above M).le_apply)
  rw [rest _ _ (not_lt.mp f)]
  exact strict_above M (up_strict h)

theorem leap (x : I) (n : ℕ) : s n < (jump x)^[n+1] x := by
  induction n with
  | zero =>
    rw [Function.iterate_one,rest _ _ le_rfl]
    exact high _
  | succ n ih =>
    have e : x ≤ (jump x)^[n+1] x := ((strict_jump x).iterate _).le_apply
    rw [Function.iterate_succ_apply',rest _ _ e,←show up M (s n) = s (n+1) from
      shift_seed M _ succ_strict n]
    exact (up_strict ih).trans_le (strict_above M).le_apply

theorem reaches (x y : I) : ∃ n, y < (jump x)^[n] x := by
  obtain ⟨n,l⟩ := RealizePair.seed_cofinal M y
  exact ⟨n+1,l.trans (leap x n)⟩

theorem first (x : I) : x < jump x x := by
  refine lt_of_le_of_ne (strict_jump x).le_apply ?_
  intro e
  obtain ⟨n,h⟩ := reaches x x
  exact lt_irrefl x (h.trans_eq (Function.iterate_fixed e.symm n))

end Ambient
end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.tail_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.tail_high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.read_above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.strict_above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.strict_jump
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.leap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.reaches
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.Ambient.first
