import LogicUnity.CrossRepo.JointPinsCardinalRelabelRankBound

/-!
# A necessary interpolation and reflection test from at most four inputs
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy



namespace SingleMap
open First
variable {L : Leveled} {n i j : ℕ} {p q r f g : ℕ → ℕ}
variable {F H : Set (IterUlt M)} {x y z : IterUlt M}
local notation "σ" => seed (M:=M)

variable (a : Blocks p) (b : StrictMono q) (d : StrictMono r)
local notation "P" => shift M p a.mono
local notation "Q" => shift M q b
local notation "R" => shift M r d

structure Smooth (M : NormalMeasure Ω) (a : Blocks p) (b : StrictMono q)
    (d : StrictMono r) : Prop where
  reflects : ∀ x, shift M _ b x ∈ Set.range (shift M _ a.mono) →
    x ∈ Set.range (shift M _ a.mono)
  lower : ∀ x z, shift M _ a.mono z < shift M _ b x →
    ∃ w, shift M _ a.mono w ≤ x ∧ z < shift M _ d w

def Fits (F : Set I) :=
  ∃ t : I → I, Function.LeftInverse t P ∧ StrictMonoOn t F ∧ Ground.Square F t b d

def Four (M : NormalMeasure Ω) (a : Blocks p) (b : StrictMono q) (d : StrictMono r) :=
  ∀ x y z w : IterUlt M, Fits a b d {x,y,z,w}

theorem four_of_fits (u : ∀ F : Set I, First.Small F → Fits a b d F) : Four M a b d := by
  intro x y z w
  have s : First.Small ({w} : Set I) := (First.Small.nat (fun _ => w)).sub (by
    rintro _ rfl
    exact ⟨0,rfl⟩)
  exact u _ (((s.insert z).insert y).insert x)

theorem necessary (t : Four M a b d) : Smooth M a b d := by
  constructor
  · rintro x ⟨z,h⟩
    obtain ⟨u,y,_,l⟩ := t x x x x
    have w : R (u x) = z := by rw [←l x (by simp),←h,y _]
    obtain ⟨v,c,m,k⟩ := t x (P (u x)) x x
    have g : R (v x) = z := by rw [←k x (by simp),←h,c _]
    exact ⟨u x,m.injOn (by simp) (by simp)
      ((c _).trans ((shift_strictMono M _ d).injective (w.trans g.symm)))⟩
  intro x z h
  let T := {w | x < P w}
  obtain ⟨i,q⟩ := RealizePair.seed_cofinal M x
  have o : T.Nonempty := ⟨σ i,q.trans_le (shift_strictMono M _ a.mono).le_apply⟩
  let w := wellFounded_lt.min T o
  have u : x < P w := wellFounded_lt.min_mem T o
  obtain ⟨v,c,m,k⟩ := t x (P w) (P z) (Q x)
  have y : v x < w := (m (by simp) (by simp) u).trans_eq (c _)
  refine ⟨v x,le_of_not_gt (fun e => wellFounded_lt.not_lt_min T e y),?_⟩
  exact (c z).symm.trans_lt ((m (by simp) (by simp) h).trans_eq (k x (by simp)))

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.four_of_fits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.necessary
