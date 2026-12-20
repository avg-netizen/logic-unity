import LogicUnity.CrossRepo.JointPinsCardinalMapZero

/-!
# Four points force the axis equation and the first-movement equation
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

variable (a : Blocks p) (b : StrictMono q) (d : StrictMono r)
local notation "P" => shift M p a.mono
local notation "Q" => shift M q b
local notation "R" => shift M r d

variable (m : Four M a b d)
include m

theorem at_axis (i : ℕ) : q (p i) = p (r i) := by
  obtain ⟨t,u,v,w⟩ := m (P (σ i)) (P (σ (r i))) (Q (P (σ i))) (σ i)
  have e : t (Q (P (σ i))) = t (P (σ (r i))) := by
    rw [w _ (by simp),u _,u _,shift_seed]
  have k := v.injOn (by simp) (by simp) e
  rw [shift_seed,shift_seed,shift_seed] at k
  exact (seed_strictMono M).injective k

theorem fixed (t : ∀ j < n, r j = j) (l : i < p n) : q i = i := by
  obtain ⟨g,w,v,s⟩ := m (σ i) (Q (σ i)) (P (σ n)) (σ n)
  have k : σ i < P (σ n) := (seed_strictMono M l).trans_eq (shift_seed M _ a.mono n).symm
  have y := (v (by simp) (by simp) k).trans_eq (w _)
  have e : g (Q (σ i)) = g (σ i) := (s _ (by simp)).trans (shift_fix_lt_seed M _ d n t y)
  have u := v.injOn (by simp) (by simp) e
  rw [shift_seed] at u
  exact (seed_strictMono M).injective u

theorem axis_first (t : RealizeClosedShifts.First r n) :
    RealizeClosedShifts.First q (p n) :=
  ⟨fun _ => fixed a b d m t.1,by rw [at_axis a b d m];exact a.mono t.2⟩

theorem identity (h : r = id) : q = id := by
  subst r
  funext i
  exact fixed a b d m (n:=i+1) (fun _ _ => rfl)
    ((Nat.lt_succ_self _).trans_le (a.mono.id_le _))

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.at_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.axis_first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.identity
