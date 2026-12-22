import LogicUnity.CrossRepo.JointPinsWellorderWindowArithmetic
import LogicUnity.CrossRepo.JointPinsWellorderExtensionEntries
import LogicUnity.CrossRepo.JointPinsWellorderExtensionLabels

/-!
# A tree trying all strict edges, action bounds and root challenges
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}
universe v
variable {L : Type v} {B B' : PrefixData (Set.Iio o) L}
variable {T T' : PrefixTree (Set.Iio o) L}

def ComparisonQuery.good {α : Type*} [LinearOrder α] (H : ℕ → α → α)
    (c : ComparisonQuery → α) (q : ComparisonQuery) (n : ℕ) (x : ℕ → α) :=
  (q.root < n → x q.root < c q) ∧
    (∀ i k, (i < n ∧ k < n ∧ q.sys.lt i k) → x i < x k) ∧
    ∀ m i k, (i < n ∧ k < n ∧ q.sys.move m i k) → x k ≤ H m (x i)

def comparisonTree {α : Type*} [LinearOrder α] (H : ℕ → α → α)
    (c : ComparisonQuery → α) : PrefixTree α ComparisonQuery where
  ok := ComparisonQuery.good H c
  empty := by simp [ComparisonQuery.good]
  take := by
    rintro q n x ⟨b,u,v⟩ m l y e
    refine ⟨fun t => (e _ t).trans_lt (b (t.trans_le l)),?_,?_⟩
    · rintro i k ⟨s,t,r⟩
      rw [e _ s,e _ t]
      exact u _ _ ⟨s.trans_le l,t.trans_le l,r⟩
    rintro d i k ⟨s,t,r⟩
    rw [e _ s,e _ t]
    exact v _ _ _ ⟨s.trans_le l,t.trans_le l,r⟩

theorem comparison_branch {α : Type*} [LinearOrder α] (H : ℕ → α → α)
    (c : ComparisonQuery → α) (q : ComparisonQuery) (x : ℕ → α) :
    (comparisonTree H c).Branch q x ↔ q.sys.Solves H x ∧ x q.root < c q := by
  constructor
  · intro h
    refine ⟨⟨fun i k r => ?_,fun d i k r => ?_⟩,(h (q.root+1)).1 (Nat.lt_succ_self _)⟩
    · exact (h (i+k+1)).2.1 _ _ ⟨by omega,by omega,r⟩
    exact (h (i+k+1)).2.2 d _ _ ⟨by omega,by omega,r⟩
  rintro ⟨m,u⟩ n
  exact ⟨fun _ => u,fun _ _ t => m.1 _ _ t.2.2,fun d _ _ t => m.2 d _ _ t.2.2⟩

theorem read_comparison_tree (c : ComparisonQuery → O) :
    ReadsTree z (comparisonTree act c) (comparisonTree (Bounds.tail act) ((j) ∘ c)) := by
  intro p l n F w h
  change Seed z p (fun a => ComparisonQuery.good act c l n (fun i => F i a)) ↔
    ComparisonQuery.good (Bounds.tail act) ((j) ∘ c) l n w
  have root := Seed.agree z ((h l.root).lt z (Value.constant z p (c l))).symm
  have u := (Seed.all_iff z (fun i a => ∀ k, F i a < F k a ↔ w i < w k) (p:=p)).mpr
    (fun i => (Seed.all_iff z _).mpr fun k => Seed.agree z ((h i).lt z (h k)).symm)
  have v : Seed z p (fun a => ∀ m i k,
      F k a ≤ (U) m (F i a) ↔ w k ≤ (U) (m+1) (w i)) :=
    (Seed.all_iff z _).mpr fun m => (Seed.all_iff z _).mpr fun i =>
      (Seed.all_iff z _).mpr fun k =>
        Seed.agree z ((h k).le z ((h i).comp z (Value.shift z _ m))).symm
  apply Seed.extract
  refine ((root.both z u).both z v).mono z ?_
  rintro a ⟨⟨r,s⟩,t⟩
  unfold ComparisonQuery.good
  simp only [Function.comp_apply,r,s,Bounds.tail,Bounds.actions,t]

#print axioms comparison_branch
#print axioms read_comparison_tree

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
