import LogicUnity.CrossRepo.JointPinsWellorderDemandCost

/-!
# Reading a bounded support strictly preserves order and lowers the remaining demands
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
variable [WellFoundedLT X] [Countable X]

theorem lower (F : Finset X) (t : a ∈ T.val) (h : FitsAt z ρ F a) (k : ℕ) :
    demand z (value z ρ T F a) k ≤ demand z a (F.card + k) := by
  induction F using Finset.induction_on_max generalizing k with
  | empty => rw [value_nil,Finset.card_empty,Nat.zero_add]
  | insert x F u ih =>
    obtain ⟨p,q⟩ := (fits_last z u).mp h
    have d : demand z (value z ρ T F a) 0 ≤ ρ x := (ih p 0).trans q
    rw [value_last z u,Finset.card_insert_of_notMem (max_fresh u),
      Nat.add_right_comm F.card 1 k,Nat.add_assoc]
    exact ((reader_spec z _ _).lower _ ⟨prepared z u t,d⟩ k).trans (ih p _)

theorem ready (u : ∀ c ∈ F, c < x) (t : a ∈ T.val) (h : FitsAt z ρ (insert x F) a) :
    value z ρ T F a ∈ Allowed z (ρ x) (rows z ρ T x).val :=
  ⟨prepared z u t,(lower z F t ((fits_last z u).mp h).1 0).trans ((fits_last z u).mp h).2⟩

theorem strict (F : Finset X) (s : a ∈ T.val) (t : b ∈ T.val)
    (h : FitsAt z ρ F a) (v : FitsAt z ρ F b) (l : a < b) :
    value z ρ T F a < value z ρ T F b := by
  induction F using Finset.induction_on_max with
  | empty => rw [value_nil,value_nil]; exact l
  | insert x F u ih =>
    rw [value_last z u,value_last z u]
    exact (reader_spec z _ _).strict (ready z u s h) (ready z u t v)
      (ih ((fits_last z u).mp h).1 ((fits_last z u).mp v).1)

theorem shift (F : Finset X) (t : a ∈ T.val) (h : FitsAt z ρ F a) (k : ℕ) :
    value z ρ T F ((U) (F.card+k) a) = (U) k (value z ρ T F a) := by
  induction F using Finset.induction_on_max generalizing k with
  | empty => rw [value_nil,value_nil,Finset.card_empty,Nat.zero_add]
  | insert x F u ih =>
    rw [value_last z u,value_last z u,Finset.card_insert_of_notMem (max_fresh u),
      Nat.add_right_comm F.card 1 k,Nat.add_assoc,ih ((fits_last z u).mp h).1 (k+1)]
    exact (reader_spec z _ _).shift _ (ready z u t h) k

theorem cancel_last (u : ∀ c ∈ F, c < x) (t : a ∈ T.val) (h : FitsAt z ρ F a) :
    value z ρ T (insert x F) ((U) (pos F x) a) = value z ρ T F a := by
  rw [value_last z u,max_pos u,← Nat.add_zero F.card,shift z F t h]
  exact (reader_spec z _ _).absorb _

theorem splice (v : x ∉ F) (t : a ∈ T.val) (h : FitsAt z ρ F a) :
    value z ρ T (insert x F) ((U) (pos F x) a) = value z ρ T F a := by
  induction F using Finset.induction_on_max with
  | empty => exact cancel_last z (by simp) t h
  | insert c F u ih =>
    rcases lt_or_ge c x with l|l
    · exact cancel_last z (fun a r => by
        rcases Finset.mem_insert.mp r with rfl|r
        · exact l
        exact (u _ r).trans l) t h
    have m : x < c := lt_of_le_of_ne l (by rintro rfl; exact v (Finset.mem_insert_self ..))
    have k : ∀ a ∈ insert x F, a < c := by
      intro a r
      rcases Finset.mem_insert.mp r with rfl|r
      · exact m
      exact u _ r
    rw [pos_left l,Finset.insert_comm,value_last z k,value_last z u,
      ih (fun r => v (Finset.mem_insert_of_mem r)) ((fits_last z u).mp h).1]

#print axioms lower
#print axioms ready
#print axioms strict
#print axioms shift
#print axioms cancel_last
#print axioms splice

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
