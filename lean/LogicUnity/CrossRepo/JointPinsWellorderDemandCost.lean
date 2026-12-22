import LogicUnity.CrossRepo.JointPinsWellorderDemandRow

/-!
# Bounds tested only at the positions actually used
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
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act (universeAlgebra ho) (uWord (universeAlgebra ho) z i)
open Bounds Windows
variable {ρ : X → Set.Iio o} {S : Set (Set.Iio o)}
open RootCover (SmallSet)
variable {T : SmallSet (Set.Iio o)}

def FitsAt (ρ : X → O) (F : Finset X) (a : O) :=
  ∀ c ∈ F, demand z a (pos F c) ≤ ρ c

theorem fits_nil (ρ : X → O) (a : O) : FitsAt z ρ ∅ a := by
  intro c h
  exact (Finset.notMem_empty c h).elim

theorem fits_last (h : ∀ c ∈ F, c < x) :
    FitsAt z ρ (insert x F) a ↔ FitsAt z ρ F a ∧ demand z a F.card ≤ ρ x := by
  constructor
  · intro t
    have w := t x (Finset.mem_insert_self ..)
    rw [pos_left le_rfl,max_pos h] at w
    refine ⟨fun c u => ?_,w⟩
    have q := t c (Finset.mem_insert_of_mem u)
    rwa [pos_left (h _ u).le] at q
  rintro ⟨t,u⟩ c v
  rcases Finset.mem_insert.mp v with rfl|m
  · rwa [pos_left le_rfl,max_pos h]
  rw [pos_left (h _ m).le]
  exact t _ m

theorem fits_move (t : x ∉ F) :
    FitsAt z ρ (insert x F) ((U) (pos F x) a) ↔ FitsAt z ρ F a := by
  have e (c) (h : c ∈ F) :
      demand z ((U) (pos F x) a) (pos (insert x F) c) = demand z a (pos F c) := by
    rw [new_pos t h,demand_skip]
  constructor
  · intro h c v
    rw [←e c v]
    exact h c (Finset.mem_insert_of_mem v)
  intro h c v
  rcases Finset.mem_insert.mp v with rfl|m
  · rw [pos_left le_rfl,demand_hole]
    exact show (0 : Ordinal) ≤ (ρ c).val from bot_le
  rw [e c m]
  exact h _ m

variable [WellFoundedLT X] [Countable X]

noncomputable def value (ρ : X → O) (T : SmallSet O) (F : Finset X) (a : O) :=
  (F.sort (· ≥ ·)).foldr (takeAt z ρ T) a

theorem value_nil (ρ : X → O) (T : SmallSet O) (a : O) : value z ρ T ∅ a = a := by
  simp [value]

theorem value_last (u : ∀ c ∈ F, c < x) (a : O) :
    value z ρ T (insert x F) a = takeAt z ρ T x (value z ρ T F a) := by
  rw [value,Finset.sort_insert (· ≥ ·) (fun c h => (u c h).le) (max_fresh u)]
  rfl

theorem prepared (u : ∀ c ∈ F, c < x) (h : a ∈ T.val) :
    value z ρ T F a ∈ (rows z ρ T x).val := by
  induction F using Finset.induction_on_max generalizing x with
  | empty => rw [value_nil]; exact row_base z _ h
  | insert c G v ih =>
    rw [value_last z v]
    exact row_later z (u _ (Finset.mem_insert_self ..)) (ih v)

#print axioms fits_nil
#print axioms fits_last
#print axioms fits_move
#print axioms value_nil
#print axioms value_last
#print axioms prepared

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
