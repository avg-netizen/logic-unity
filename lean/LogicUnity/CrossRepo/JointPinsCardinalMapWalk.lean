import LogicUnity.CrossRepo.JointPinsCardinalMapClosure

/-!
# Interpolation for every canonical relabeling of a rooted algebra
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

open Relabel (path path_strict path_axis walk walk_axis walk_strict walk_at Covers)
open Reindex (route strict word match_word)
variable (D : EmbeddingAlgebra.{0,v} ℕ) (u : D.A)
local notation "κ" => kappa D u


theorem covered : Covers D u := fun j =>
  ⟨j+1,(Nat.lt_succ_self _).trans_le ((kappa_strictMono D u).id_le _)⟩

variable (root : kappa D u 0 = 0)

include root in
theorem axis : Blocks (κ) := ⟨kappa_strictMono D u,root⟩

theorem paths (l : List ℕ) :
    Smooth M (axis D u root) (path_strict D u l) (strict l) := by
  induction l with
  | nil =>
    constructor
    · intro x h
      change shift M id strictMono_id x ∈ _ at h
      rwa [shift_id] at h
    intro x z h
    change _ < shift M id strictMono_id x at h
    rw [shift_id] at h
    obtain ⟨w,y,c⟩ := section_bound (axis D u root)
      (First.Small.nat (fun _ => z)) (x:=x) (by rintro _ ⟨_,rfl⟩; exact h)
    exact ⟨w,y,(c z ⟨0,rfl⟩).trans_eq (shift_id M _).symm⟩
  | cons i l s =>
    have p := AnySlot.indices D u (n:=i) root
    have y := necessary (axis D u root) p.inc (skipAt_mono i) (M:=M)
      (four_of_fits _ _ _ (fun _ m => p.inverse m))
    exact comp _ _ _ _ _ (path_axis D u l) y s

theorem walks (h : StrictMono f) :
    Smooth M (axis D u root) (walk_strict D u (covered D u) h) h := by
  apply limit
  intro n
  refine ⟨_,_,_,_,paths D u root (word h n),?_,fun _ t => match_word h t.le⟩
  intro i t
  have b : i < κ n := t.trans_le ((kappa_strictMono D u).id_le _)
  exact (walk_at D u (covered D u) h (fun _ p => match_word h p.le) b).symm

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.paths
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.walks
