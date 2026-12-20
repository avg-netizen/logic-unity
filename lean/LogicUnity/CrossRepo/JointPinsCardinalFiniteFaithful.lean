import LogicUnity.CrossRepo.JointPinsCardinalRankIntertwine

/-!
# Faithful models for all finite omission diagrams from one rank embedding

For arbitrary omission sets, the only remaining alternative to
finiteness is the all-orders critical test. One fixed marked copy
works for both the full language at the selector bound and the
binary language up to its exact universal threshold.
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

include ho hf

theorem rank_slot : SlotTest S ↔ S.Finite ∨ Full.Limit.Critical := by
  have t := rank_total (ho:=ho) f hf
  refine ⟨fun h => S.finite_or_infinite.imp_right h.2.2,fun h => ?_⟩
  exact ⟨t,fun i _ => ⟨leveled_of_F t,
    Rank.all_squares (Hierarchy.generator ho f hf) (leveled_of_F t) i⟩,
    fun b => h.resolve_left b⟩

theorem rank_entries (M : NormalMeasure Ω) :
    Full.Entries M S ↔ S.Finite ∨ Full.Limit.Critical :=
  (entry_classification M).trans (rank_slot ho f hf)

theorem rank_faithful (l : ℵ₀ ≤ c) (d : #Y ≤ c) (h : c < selectorSize M) :
    FaithfulOn S Y c ↔ S.Finite ∨ Full.Limit.Critical :=
  ⟨fun a => S.finite_or_infinite.imp_right fun b => infinite_forces b a.native,
    fun t => from_slots l d h ((rank_slot ho f hf).mpr t)⟩

theorem rank_upgrade (l : ℵ₀ ≤ c) (d : #Y ≤ c) (h : c < selectorSize M) :
    NativeOn S Y c ↔ FaithfulOn S Y c :=
  ⟨fun a => (rank_faithful ho f hf l d h).mpr (S.finite_or_infinite.imp_right
    fun b => infinite_forces b a),fun a => a.native⟩

variable (M) in
theorem rank_both :
    ∃ g : Ω → Ω, StrictMono g ∧ {x | g x = x} ∈ M.U ∧
      (∀ x : I, Expansion.Actual (Full.Thin.trim g x)) ∧
      ∀ (S : Set ℕ) (c : Cardinal.{u}), ℵ₀ ≤ c →
        (c < selectorSize M → (Expansion.Every (M:=M) S c (Expansion.MarkedFaithful g) ↔
          S.Finite ∨ Full.Limit.Critical)) ∧
        ((∀ F : Set I, #F ≤ c → (∀ x ∈ F, Double.Short x) → Unary.Strong g S F c) ↔
          (S.Finite ∨ Full.Limit.Critical) ∧ c < δ) := by
  obtain ⟨_,_,g,_,v,t,w⟩ := Expansion.ready M
  refine ⟨g,t.strict,t.fixed,Expansion.Ambient.actual v t,fun S c l => ⟨fun u => ⟨?_,?_⟩,?_,?_⟩⟩
  · intro a
    exact (rank_faithful ho f hf l (by simp) u).mp (a ∅ (by simp)).native
  · intro a
    apply Expansion.marked_faithful v t w.natural l
    exact (Expansion.faithful_iff l).mp fun _ d => (rank_faithful ho f hf l d u).mpr a
  · intro a
    obtain ⟨q,e⟩ := (models (S:=S) (M:=M) l).mp fun _ d y => (a _ d y).on
    exact ⟨S.finite_or_infinite.imp_right q.2.2,e⟩
  exact fun a _ d b => Shape.faithful v t w.natural Shape.doubleStable Shape.doubleCopies
    l d a.2 b ((rank_entries ho f hf M).mpr a.1)

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_slot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_entries
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_upgrade
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.rank_both
