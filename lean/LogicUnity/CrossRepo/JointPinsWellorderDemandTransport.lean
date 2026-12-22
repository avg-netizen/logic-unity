import LogicUnity.CrossRepo.JointPinsWellorderDemandWalk

/-!
# Commutation and cancellation with finitely many unrestricted positions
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
variable [WellFoundedLT X] [Countable X]

theorem walk_lower (h₀ : Monotone m) (t : a ∈ T.val) (h : Admits z m r F a)
    (v : ∀ c ∈ F, m c ≤ k) :
    tier z (walk z m r T F a) k ≤ tier z a (k + F.card) := by
  induction F using Finset.induction_on_max generalizing k with
  | empty => rw [walk_nil,Finset.card_empty,Nat.add_zero]
  | insert x F u ih =>
    obtain ⟨p,q⟩ := (admits_last z u).mp h
    have g : walk z m r T F a ∈ ReadyAt z (m x) (r x) (zones z m r T x) :=
      ⟨in_zone z u t,(ih p (k := m x) (fun _ y => h₀ (u _ y).le)).trans q⟩
    rw [walk_last z u,Finset.card_insert_of_notMem (max_fresh u),
      show k+(F.card+1) = k+1+F.card by omega]
    exact (scan_lower z g (v _ (Finset.mem_insert_self ..))).trans
      (ih p (fun _ y => Nat.le_succ_of_le (v _ (Finset.mem_insert_of_mem y))))

theorem walk_ready (h₀ : Monotone m) (u : ∀ c ∈ F, c < x) (t : a ∈ T.val)
    (h : Admits z m r (insert x F) a) :
    walk z m r T F a ∈ ReadyAt z (m x) (r x) (zones z m r T x) :=
  ⟨in_zone z u t,(walk_lower z h₀ t ((admits_last z u).mp h).1
    (fun _ y => h₀ (u _ y).le)).trans ((admits_last z u).mp h).2⟩

theorem walk_strict (h₀ : Monotone m) (s : a ∈ T.val) (t : b ∈ T.val)
    (h : Admits z m r F a) (v : Admits z m r F b) (l : a < b) :
    walk z m r T F a < walk z m r T F b := by
  induction F using Finset.induction_on_max with
  | empty => rw [walk_nil,walk_nil]; exact l
  | insert x F u ih =>
    rw [walk_last z u,walk_last z u]
    exact scan_strict z _ _ _ (walk_ready z h₀ u s h) (walk_ready z h₀ u t v)
      (ih ((admits_last z u).mp h).1 ((admits_last z u).mp v).1)

theorem walk_shift (h₀ : Monotone m) (t : a ∈ T.val) (h : Admits z m r F a)
    (v : ∀ c ∈ F, m c ≤ k) :
    walk z m r T F ((U) (k + F.card) a) = (U) k (walk z m r T F a) := by
  induction F using Finset.induction_on_max generalizing k with
  | empty => rw [walk_nil,walk_nil,Finset.card_empty,Nat.add_zero]
  | insert x F u ih =>
    rw [walk_last z u,walk_last z u,Finset.card_insert_of_notMem (max_fresh u),
      show k+(F.card+1) = k+1+F.card by omega,ih ((admits_last z u).mp h).1 (k:=k+1)
        (fun _ y => Nat.le_succ_of_le (v _ (Finset.mem_insert_of_mem y)))]
    exact scan_shift z (walk_ready z h₀ u t h) (v _ (Finset.mem_insert_self ..))

theorem walk_cancel (h₀ : Monotone m) (u : ∀ c ∈ F, c < x) (t : a ∈ T.val)
    (h : Admits z m r F a) :
    walk z m r T (insert x F) ((U) (m x + pos F x) a) = walk z m r T F a := by
  rw [walk_last z u,max_pos u,walk_shift z h₀ t h (fun _ y => h₀ (u _ y).le)]
  exact scan_absorb z _ _ _ _

theorem walk_splice (h₀ : Monotone m) (v : x ∉ F) (t : a ∈ T.val) (h : Admits z m r F a) :
    walk z m r T (insert x F) ((U) (m x + pos F x) a) = walk z m r T F a := by
  induction F using Finset.induction_on_max with
  | empty => exact walk_cancel z h₀ (by simp) t h
  | insert c F u ih =>
    rcases lt_or_ge c x with l|l
    · exact walk_cancel z h₀ (fun a r => by
        rcases Finset.mem_insert.mp r with rfl|r
        · exact l
        exact (u _ r).trans l) t h
    have m : x < c := lt_of_le_of_ne l (by rintro rfl; exact v (Finset.mem_insert_self ..))
    have k : ∀ a ∈ insert x F, a < c := by
      intro a r
      rcases Finset.mem_insert.mp r with rfl|r
      · exact m
      exact u _ r
    rw [pos_left l,Finset.insert_comm,walk_last z k,walk_last z u,
      ih (fun r => v (Finset.mem_insert_of_mem r)) ((admits_last z u).mp h).1]

#print axioms walk_lower
#print axioms walk_ready
#print axioms walk_strict
#print axioms walk_shift
#print axioms walk_cancel
#print axioms walk_splice

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
