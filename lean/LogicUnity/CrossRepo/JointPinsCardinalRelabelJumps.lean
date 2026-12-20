import LogicUnity.CrossRepo.JointPinsCardinalRelabelHidden

/-!
# Separating the successive jumps of an increasing relabeling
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


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

open Reindex (initial initial_on initial_after initial_mono)

def extra (f : ℕ → ℕ) (n : ℕ) := f (n+3) - (f (n+2)+1)

def jumps (f : ℕ → ℕ) : Set ℕ := {n | 0 < extra f n}

def holes (n p i : ℕ) := if i < n+3 then i else i+p

theorem holes_mono (n p : ℕ) : StrictMono (holes n p) := by
  intro i j h
  unfold holes
  split_ifs <;> omega

theorem holes_add (n p : ℕ) :
    skipAt (n+3) ∘ holes n p = holes n (p+1) := by
  funext i
  simp only [Function.comp_apply,holes,skipAt]
  split_ifs <;> omega

theorem new_prefix (h : StrictMono f) (n : ℕ) :
    initial f (n+3) = initial f (n+2) ∘ holes n (extra f n) := by
  funext i
  rw [Function.comp_apply,holes]
  split
  next l => rw [initial_on h l.le,initial_on h (Nat.le_of_lt_succ l)]
  next l =>
    have r : n+3 ≤ i := le_of_not_gt l
    have d : f (n+2) < f (n+3) := h (Nat.lt_succ_self _)
    have w : n+2 ≤ f (n+2) := h.id_le _
    have q := Nat.sub_add_cancel w
    have a := Nat.sub_add_cancel (show f (n+2)+1 ≤ f (n+3) from d)
    have b := Nat.sub_add_cancel (show n+3 ≤ f (n+3) from h.id_le _)
    rw [initial_after f _ r,initial_after f (n+2) (by omega)]
    unfold extra
    omega

theorem infinite_jumps (h : StrictMono f) (p : ∀ n, ¬Reindex.Tail f n) :
    (jumps f).Infinite := by
  intro e
  obtain ⟨n,t⟩ := e.bddAbove
  apply p (n+3)
  intro i d
  have w : f i < f (i+1) := h (Nat.lt_succ_self _)
  by_contra r
  have s : i-2 ∈ jumps f := by
    change 0 < extra f _
    rw [extra,show i-2+3=i+1 by omega,show i-2+2=i by omega]
    omega
  have := t s
  omega

theorem of_jump (q : n ∈ jumps f) : f ≠ id := by
  rintro rfl
  simp [jumps,extra] at q

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.holes_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.holes_add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.new_prefix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.infinite_jumps
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.of_jump
