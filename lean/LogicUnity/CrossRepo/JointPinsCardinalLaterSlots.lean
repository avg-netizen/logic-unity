import LogicUnity.CrossRepo.JointPinsCardinalLaterPattern

/-!
# Discarding initial noncritical dyadic slots

All critical points are block starts. The maps preserve block starts,
and the tail of the slot action already determines every table value.
Hence the noninitial slots in any finite collection of initial blocks
can be dropped without losing faithfulness.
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

namespace Later
variable {H F G K : Set (IterUlt M)} {x y : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

namespace Compact
open RealizeDyadicSlots RealizeDyadicApplication
variable {L : Leveled} {m : ℕ}


def pick (m i : ℕ) := if i < m then start i else start m + (i-m)

theorem early (h : i ≤ m) : pick m i = start i := by
  rcases h.eq_or_lt with rfl|l
  · simp [pick]
  exact if_pos l

theorem inc (m : ℕ) : StrictMono (pick m) := by
  intro i j l
  by_cases a : j ≤ m
  · rw [early a,early (l.le.trans a)]
    exact start_mono l
  by_cases b : i ≤ m
  · rw [early b,pick,if_neg (by omega)]
    exact (start_mono.monotone b).trans_lt (by omega)
  unfold pick
  split_ifs <;> omega

theorem late (e : start m ≤ i) : i ∈ Set.range (pick m) := by
  refine ⟨m+(i-start m),?_⟩
  rw [pick,if_neg (by omega)]
  omega

theorem covers (m i : ℕ) : start i ∈ Set.range (pick m) := by
  rcases le_total i m with l|l
  · exact ⟨i,early l⟩
  exact late (start_mono.monotone l)

theorem critical (a : Active L) : cut a ∈ Set.range (pick m) := by
  obtain ⟨t,h⟩ := a.property.1
  obtain ⟨i,d⟩ := (h.first (first_cut a)).exists
  rw [←d]
  exact covers _ _

theorem stable (a : Active L) (i : ℕ) : a.val (pick m i) ∈ Set.range (pick m) := by
  rcases le_total i m with l|l
  · obtain ⟨t,h⟩ := a.property.1
    obtain ⟨j,k⟩ := (h (start i)).exists
    rw [early l,k,move_start]
    exact covers _ _
  have e : start m ≤ pick m i := (early (le_refl m)).symm.trans_le ((inc m).monotone l)
  exact late (e.trans (a.property.1.mono.id_le _))

theorem faith (a b : Active L) (e : ∀ i, a.val (pick m i) = b.val (pick m i)) : a = b := by
  apply Subtype.ext
  apply a.property.1.ext b.property.1
  intro n
  let N := max m n
  have d : table a.val N = table b.val N := by
    obtain ⟨i,l⟩ := late ((start_mono.monotone (le_max_left m n)).trans
      (mark_bounds N .gen).1)
    unfold RealizeDyadicApplication.table
    rw [←l,e]
  obtain ⟨t,h⟩ := a.property.1
  obtain ⟨r,k⟩ := b.property.1
  obtain ⟨i,⟨j,u⟩,q,w⟩ := (((h.table_eq N).and (k.table_eq N)).and
    ((h.table_eq n).and (k.table_eq n))).exists
  exact q.trans ((RealizeDyadicApplication.agree_below (j.symm.trans (d.trans u)) n (le_max_right m n)).trans w.symm)

end Compact
end Later
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.pick
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.early
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.inc
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.late
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.covers
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.stable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.Compact.faith
