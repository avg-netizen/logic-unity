import LogicUnity.CrossRepo.JointPinsCardinalRelabelLocal

/-!
# All increasing maps act on every cofinal carrier

The action is the unique one locally agreeing with finite
omission words. Agreement up to a critical iterate has the
same exact finite characterization as for those words.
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

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable (B : EmbeddingAlgebra.{u,v} X) (z : B.A)
local notation "κ" => kappa B z
local notation "U" => fun n => B.act (uWord B z n)

def Covers := ∀ x, ∃ n, x < κ n

variable (d : Covers B z)

noncomputable def walk (h : StrictMono f) (x : X) :=
  path B z (word h (d x).choose) x

theorem walk_at (h : StrictMono f) (v : ∀ i < n, route l i = f i)
    {x : X} (m : x < κ n) : walk B z d h x = path B z l x := by
  let b := (d x).choose
  have t : x < κ (min b n) := by
    rcases min_choice b n with e|e
    · rw [e]
      exact (d x).choose_spec
    rw [e]
    exact m
  exact agree B z (fun _ w => (match_word h (lt_min_iff.mp w).1.le).trans
    (v _ (lt_min_iff.mp w).2).symm) t

theorem walk_axis (h : StrictMono f) (i : ℕ) : walk B z d h (κ i) = κ (f i) := by
  rw [walk_at B z d h (l:=word h (i+1)) (fun _ p => match_word h p.le)
    (kappa_lt_succ B z i),path_axis,match_word h (Nat.le_succ i)]

theorem walk_strict (h : StrictMono f) : StrictMono (walk B z d h) := by
  intro x y t
  obtain ⟨n,v⟩ := d y
  have r := fun i (p : i < n) => match_word h p.le
  rw [walk_at B z d h r v,walk_at B z d h r (t.trans v)]
  exact path_strict B z _ t

theorem prefix_iff (h : StrictMono f) (k : StrictMono g) (n : ℕ) :
    (∀ x < κ n, walk B z d h x = walk B z d k x) ↔ ∀ i < n, f i = g i := by
  constructor
  · intro r i t
    exact (kappa_strictMono B z).injective ((walk_axis B z d h i).symm.trans
      ((r _ (kappa_strictMono B z t)).trans (walk_axis B z d k i)))
  intro r x t
  exact (walk_at B z d h (l:=word h n) (fun _ p => match_word h p.le) t).trans
    (walk_at B z d k (l:=word h n) (fun i p => (match_word h p.le).trans (r i p)) t).symm

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.walk_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.prefix_iff
