import LogicUnity.CrossRepo.JointPinsCardinalFiniteBinary
import LogicUnity.CrossRepo.JointPinsWellorderSquareOrder

/-!
# Finite omission diagrams from a rank embedding

For any ordered algebra, comparison at the critical values is exactly
period comparison. Apply pointwise ordinal comparison for the rank
algebra to obtain the finite diagrams in every measured ground order.
The rank embedding and the ground order can be in different universes.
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

open Stages Stages.Hierarchy
variable {o : Ordinal.{v}} (ho : Order.IsSuccPrelimit o)
variable (f : RankEmbedding o) (hf : MovesObject f)

theorem comparison {α : Type v} [LinearOrder α] [WellFoundedLT α]
    (L : Leveled) (B : EmbeddingAlgebra.{v,w} α) (x : B.A) (i : ℕ) :
    Periods i ↔ ∀ n, B.act (uWord B x (i+1)) (gamma B x n) ≤
      B.act (uWord B x i) (gamma B x n) := by
  rw [← square_iff L, Square]
  exact forall_congr' fun n => by
    rw [Full.Limit.step, Full.Limit.step, Full.moves_nat, Full.moves_nat,
      Full.moves L, Full.moves L, (RealizeAbstractTables.strict B x).le_iff_le]

include ho hf

theorem rank_periods : FTotal ∧ ∀ i, Periods i := by
  have ht := rank_total (ho:=ho) f hf
  let x := Hierarchy.generator ho f hf
  refine ⟨ht,fun i => (comparison (leveled_of_F ht) (universeAlgebra ho) x i).mpr ?_⟩
  intro n
  exact OrdinalTest.decreasing x _ (Nat.le_succ i)

theorem rank_test (t : S.Finite) : Test S :=
  periods_all.mpr (rank_periods ho f hf) _ t

theorem rank_native (l : ℵ₀ ≤ c) (d : #Y ≤ c) (h : c < selectorSize M) :
    ∀ S : Set ℕ, S.Finite → NativeOn S Y c :=
  (finite_all l d h).mpr (rank_periods ho f hf)

theorem rank_binary (l : ℵ₀ ≤ c) :
    (∀ S : Set ℕ, S.Finite → ∀ F : Set I, #F ≤ c →
      (∀ x ∈ F, Double.Short x) → Unary.On S F c) ↔ c < δ := by
  rw [finite_models l, and_iff_right (rank_periods ho f hf)]

variable (M) in
theorem rank_actual :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : I, Expansion.Actual (Full.Thin.trim g x)) ∧
      ∀ (S : Set ℕ), S.Finite → ∀ (c : Cardinal.{u}), ℵ₀ ≤ c → c < selectorSize M →
        Expansion.Every (M:=M) S c (Expansion.MarkedOn g) := by
  obtain ⟨g,a,b,u,d⟩ := ambient M
  exact ⟨g,a,b,u,fun S t c l m => (d S c l m).1.mpr (rank_test ho f hf t)⟩

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.comparison
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_periods
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_binary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_actual
