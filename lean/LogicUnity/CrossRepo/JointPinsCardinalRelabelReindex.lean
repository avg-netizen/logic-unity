import LogicUnity.CrossRepo.JointPinsCardinalRelabelRank

/-!
# The two completed actions coincide on every object

A residual index map fixing an initial segment acts trivially on
the corresponding rank cut. This allows the ordinal argument for
arbitrary increasing relabelings to be reused on signed carriers.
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

variable (L : Leveled)
local notation "S₀" => RealizeClosedShifts.system L
local notation "C₀" => RealizeClosedShifts.compositions L
local notation "κ₀" => kappa S₀ (gen L)
open Full.Limit (step read_slot)

variable {o : Ordinal.{w}} {ho : Order.IsSuccPrelimit o}
local notation "A₁" => universeAlgebra ho
local notation "C₁" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ₁" => kappa A₁ z
local notation "P" => Rank.position z.val z.prop
local notation "V" => levels o
open Rank.Completion

theorem rank_fixed (h : StrictMono f) (v : ∀ i < n, f i = i)
    {x : Space o} (t : objMem x (V (κ₁ n))) : rankMap L z h x = x := by
  by_cases k : f = id
  · subst f
    rw [rank_id]
    rfl
  have e : κ₀ n ≤ cut (arrow L h k) := by
    by_contra! p
    have m := walk_fix S₀ (gen L) (covers L) h v p
    exact (first_cut (arrow L h k)).2.ne' m
  exact arrow_fixed z (arrow L h k) (Rank.raise t
    ((rank_axis L z n).ge.trans ((Rank.position_strict z.val z.prop).monotone e)))

theorem reindex (h : StrictMono f) : rankMap L z h = Reindex.extend z h := by
  funext x
  obtain ⟨n,t⟩ := Reindex.cover z x
  obtain ⟨r,g,k,d,rfl⟩ := split h n
  change rankMap L z ((strict r).comp k) x = _
  rw [rank_comp L z (strict r) k,rank_word,Function.comp_apply,rank_fixed L z k d t]
  exact (Reindex.extend_at z ((strict r).comp k)
    (l:=r) (fun i m => congrArg (route r) (d i m).symm) t).symm

theorem rank_arrow (h : StrictMono f) (k : f ≠ id) :
    Rank.Completion.arrow z (arrow L h k) = Reindex.arrow z h k :=
  Subtype.ext (Subtype.ext (reindex L z h))

theorem reindex_image (u : (A₁).A) :
    Reindex.Lifted z u ↔ ∃ f, ∃ h : StrictMono f, ∃ k : f ≠ id,
      Rank.Completion.arrow z (arrow L h k) = u := by
  simp only [rank_arrow,Reindex.Lifted,eq_comm]
  rfl

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.reindex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.rank_arrow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.reindex_image
