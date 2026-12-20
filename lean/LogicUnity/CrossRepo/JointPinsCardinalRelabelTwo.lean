import LogicUnity.CrossRepo.JointPinsCardinalRelabelCoding

/-!
# Two specified infinite relabelings decide simultaneous agreement for any algebra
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

variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
variable {B : EmbeddingAlgebra.{v,w} X} {z : B.A}
variable {e : X → IterUlt M} {S : Set ℕ}
variable {d : Covers B z} {h : StrictMono f}
local notation "κ" => kappa B z
local notation "σ" => seed (M:=M)

theorem add_strict (a : ℕ) : StrictMono (fun i => i + a) :=
  fun _ _ b => Nat.add_lt_add_right b _

theorem next_mono : StrictMono Nat.succ := fun _ _ => Nat.succ_lt_succ

theorem Good.add (v : Good e d next_mono) (a : ℕ) :
    Good e d (add_strict a) := by
  induction a with
  | zero =>
    intro x
    change e (walk B z d (strictMono_id (α:=ℕ)) x) = shift M id strictMono_id (e x)
    rw [walk_id,shift_id]
    rfl
  | succ a ih => exact v.comp ih

theorem isolated (t : Full.Tracks ∅ B z e)
    (p : Isolates f) (u : Good e (cofinal_axis t) h)
    (v : Good e (cofinal_axis t) next_mono) :
    Full.Tracks Set.univ B z e := by
  rw [good_iff t]
  intro j _
  apply of_prefix t
  intro n
  obtain ⟨a,b,w⟩ := p j n
  exact ⟨_,_,h.comp (add_strict a),add_strict b,u.comp (v.add a),v.add b,w⟩

theorem two (t : Full.Tracks ∅ B z e) (h : StrictMono f) (p : Isolates f) :
    Full.Tracks Set.univ B z e ↔
      Good e (cofinal_axis t) h ∧ Good e (cofinal_axis t) (h.comp next_mono) :=
  ⟨fun r => ⟨good r h (all h),good r _ (all (h.comp next_mono))⟩,
    fun r => isolated t p r.1 (r.1.cancel r.2)⟩

theorem staircase_test (t : Full.Tracks ∅ B z e) :
    Full.Tracks Set.univ B z e ↔
      Good e (cofinal_axis t) staircase_mono ∧
      Good e (cofinal_axis t) (staircase_mono.comp next_mono) :=
  two t staircase_mono staircase_isolates

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.add_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.Good.add
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.isolated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.two
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.staircase_test
