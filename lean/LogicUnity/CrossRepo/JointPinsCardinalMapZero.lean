import LogicUnity.CrossRepo.JointPinsCardinalMapScale

/-!
# Sufficiency of the four-input test at the first seed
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




namespace SingleMap
open First
variable {L : Leveled} {n i j : ℕ} {p q r f g : ℕ → ℕ}
variable {F H : Set (IterUlt M)} {x y z : IterUlt M}
local notation "σ" => seed (M:=M)

open AnySlot
local notation "O" => AnySlot.zero M

variable (a : Blocks p) (u : Motion 0 q) (v : Motion 0 r)
variable (s : ∀ i, q (p i) = p (r i)) (m : Smooth M a u.mono v.mono)
local notation "P" => shift M p a.mono
local notation "Q" => shift M q u.mono
local notation "R" => shift M r v.mono

include s m

theorem inverse_zero (l : First.Small F) : Fits a u.mono v.mono F := by
  obtain ⟨g,t,k,e,_⟩ := (scale a u v s m).inverse (l.image (AnySlot.first 0))
  let h (x : I) := combine 0 (g (AnySlot.first 0 x)) (AnySlot.last 0 x)
  refine ⟨h,?_,?_,?_⟩
  · intro x
    have y := shift_first a.mono 0 x
    have z := shift_last a.mono 0 x
    rw [a.zero] at y z
    unfold h
    rw [y,z,t _,shift_fix_lt_seed _ _ _ 0 (by simp) (AnySlot.small 0 x),AnySlot.recover]
  · intro x mx y my w
    have r := lex (AnySlot.small 0 x) (AnySlot.small 0 y) (x:=AnySlot.first 0 x) (y:=AnySlot.first 0 y)
    rw [AnySlot.recover,AnySlot.recover] at r
    unfold h
    rcases r.mp w with i|⟨i,z⟩
    · exact AnySlot.step (k ⟨x,mx,rfl⟩ ⟨y,my,rfl⟩ i) (AnySlot.small 0 x) _
    rw [i]
    exact within _ _ z
  intro x mx
  have j : g (u.act (AnySlot.first 0 x)) = v.act (g (AnySlot.first 0 x)) :=
    e _ ⟨x,mx,rfl⟩
  rw [u.recover x,v.recover (h x)]
  unfold h
  rw [AnySlot.head _ (AnySlot.small _ _),AnySlot.tail _ (AnySlot.small _ _),AnySlot.head _ (AnySlot.small _ _),AnySlot.tail _ (AnySlot.small _ _),j]

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.inverse_zero
