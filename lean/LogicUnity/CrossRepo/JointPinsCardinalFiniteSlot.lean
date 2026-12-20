import LogicUnity.CrossRepo.JointPinsCardinalFiniteNative

/-!
# A finite-row comparison for the table-entry condition

At distinct target levels the period law decides the order. Ties
require only a pointwise comparison of the two rows in their common
first period. The tests here use finite evaluations exclusively.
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

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {a b : Ω} {F : Finset Ω} {n i j k r : ℕ}
variable {g : Ω → State Ω → Ω} {t : ℕ → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)

variable {e : ℕ → IterUlt M} {S : Set ℕ}

open Proofs.III25 AppMovingHighKey
variable {c : Cardinal.{u}} {Y : Set (IterUlt M)}
local notation "δ" => Order.cof (Set.Iio (s 1))

open AppMovingObserver RealizeDyadicSlots
local notation "system₀" => RealizeClosedShifts.system

def ImageAt (t : LTerm) (k m : ℕ) :=
  evalL m (.dot t (dyadic k)) = 2^m ∧ evalL (m+1) (.dot t (dyadic k)) ≠ 2^(m+1)

def Ties (i : ℕ) :=
  ∀ k m, ImageAt (uL i) k m → ImageAt (uL (i+1)) k m →
    ∀ a, 0 < a → a ≤ 2^k →
      value (2^m) (evalL m (uL i)) a ≤ value (2^m) (evalL m (uL (i+1))) a

theorem image_at (L : Leveled) (t : LTerm) (k m : ℕ) :
    ImageAt t k m ↔ action L t k = m := by
  rw [ImageAt,ne_eq,sig_zero L,sig_zero L,action]
  omega

theorem common (L : Leveled) (i : ℕ) :
    Ties i ↔ ∀ k, action L (uL i) k = action L (uL (i+1)) k →
      ∀ t, evalL (action L (uL i) k) (.dot (uL i) t) ≤
        evalL (action L (uL (i+1)) k) (.dot (uL (i+1)) t) := by
  constructor
  · intro v k h t
    rw [observe_app L,observe_app L,observer,observer,h]
    exact v k _ ((image_at L _ _ _).mpr h) ((image_at L _ _ _).mpr rfl)
      _ (evalL_range k t).1 (evalL_range k t).2
  intro v k m a b u p q
  have x := (image_at L _ _ _).mp a
  have y := (image_at L _ _ _).mp b
  have t := v k (x.trans y.symm) (shiftWord (u-1))
  rw [observe_app L,observe_app L,observer,observer,x,y,shiftWord_eval,
    Nat.sub_add_cancel p,positiveResidue_identity p q] at t
  exact t

theorem slot_compare (L : Leveled) (i : ℕ) :
    Square (D:=system₀ L) (gen L) i ↔ Periods i ∧ Ties i := by
  rw [Square,←square_iff L,Square,common L i]
  simp only [read_slot,read_critical]
  constructor
  · intro a
    constructor
    · intro k
      have d := a (start k)
      rw [move_start,move_start,start_mono.le_iff_le] at d
      exact d
    intro k h t
    have d := a (mark k t)
    rw [move_mark,move_mark] at d
    apply le_of_not_gt
    intro w
    exact d.not_gt (mark_lt.mpr (.inr ⟨h,by rw [←h] at w ⊢; exact w⟩))
  rintro ⟨a,d⟩ b
  rw [←encode b,move_mark,move_mark]
  apply le_of_not_gt
  intro h
  rcases mark_lt.mp h with l|⟨e,l⟩
  · exact (a _).not_gt l
  have t := d _ e (RealizeDyadicSlots.label b)
  exact t.not_gt l

theorem slot_square_iff : SlotSquare i ↔ (FTotal ∧ Periods i) ∧ Ties i := by
  constructor
  · rintro ⟨L,d⟩
    obtain ⟨p,t⟩ := (slot_compare L _).mp d
    exact ⟨⟨omega_forces (initial L) (root L),p⟩,t⟩
  rintro ⟨⟨t,p⟩,d⟩
  exact ⟨leveled_of_F t,(slot_compare _ _).mpr ⟨p,d⟩⟩

variable (M) in
theorem entry_rows (u : Upper S j) :
    Full.Entries M S ↔ Full.Addresses M S ∧ Ties j :=
  (entries M u).trans (slot_square_iff.trans (and_congr_left' (addresses M u).symm))

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.image_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.common
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.slot_compare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.slot_square_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.entry_rows
