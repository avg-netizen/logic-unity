import LogicUnity.CrossRepo.JointPinsWellorderDemandStage

/-!
# Reading a single position after any number of unbounded positions
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {a b d p q : Set.Iio o} {i n k : ℕ} {w : List ℕ}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}
variable {m r : X → ℕ}

noncomputable def scan (i n : ℕ) (T : SmallSet O) :=
  reader (D i) (kappa A (D i) n) T

def ReadyAt (i n : ℕ) (T : SmallSet O) := {a ∈ T.val | tier z a i ≤ n}

theorem ready_iff :
    a ∈ ReadyAt z i n T ↔ a ∈ Allowed (D i) (kappa A (D i) n) T.val := by
  unfold ReadyAt Allowed
  simp only [Set.mem_setOf_eq,← tier_iff,tier_shift,Nat.add_zero]

theorem scan_strict (i n : ℕ) (T : SmallSet O) :
    StrictMonoOn (scan z i n T) (ReadyAt z i n T) :=
  fun _ p _ q l => (reader_spec (D i) _ _).strict ((ready_iff z).mp p) ((ready_iff z).mp q) l

theorem scan_lower (h : a ∈ ReadyAt z i n T) (l : i ≤ k) :
    tier z (scan z i n T a) k ≤ tier z a (k+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_assoc,← tier_shift,← tier_shift z a i (k+1)]
  exact (tier_iff _).mpr (((reader_spec (D i) _ _).lower a ((ready_iff z).mp h) k).trans
    ((tier_iff _).mp le_rfl))

theorem scan_shift (h : a ∈ ReadyAt z i n T) (l : i ≤ k) :
    scan z i n T ((U) (k+1) a) = (U) k (scan z i n T a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have e := (reader_spec (D i) _ _).shift a ((ready_iff z).mp h) k
  dsimp only at e
  rw [shift_shift,shift_shift,← Nat.add_assoc] at e
  exact e

theorem scan_absorb (i n : ℕ) (T : SmallSet O) (a : O) :
    scan z i n T ((U) i a) = a :=
  (reader_spec (D i) _ _).absorb a

#print axioms ready_iff
#print axioms scan_strict
#print axioms scan_lower
#print axioms scan_shift
#print axioms scan_absorb

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
