import LogicUnity.CrossRepo.JointPinsWellorderDemandLocal

/-!
# Simultaneous lower bounds on a whole final part of a descent cut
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
local notation "R" => ordinals z X
local notation "routeAt" => Windows.ground z
local notation "origin" => zeroAt z
variable {y : ℕ → Height z X} {B₀ : Set (Height z X)}

def Upper (y : ℕ → Height z X) : Set (Height z X) := {a | ∃ i, y i ≤ a}

theorem many_avoid {a : Height z X} (h : ManyOn z ρ (k+K.card) F a) :
    ManyOn z ρ k (F \ K) a := by
  obtain ⟨G,v,w,u⟩ := h
  have m : G.card ≤ (G \ K).card + K.card := by
    refine (Finset.card_le_card (show G ⊆ G \ K ∪ K from ?_)).trans (Finset.card_union_le ..)
    intro c t
    by_cases l : c ∈ K
    · exact Finset.mem_union_right _ l
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨t,l⟩)
  exact ⟨G \ K,fun _ l => Finset.mem_sdiff.mpr
    ⟨v (Finset.mem_sdiff.mp l).1,(Finset.mem_sdiff.mp l).2⟩,by omega,
    fun _ l => u _ (Finset.mem_sdiff.mp l).1⟩

variable [WellFoundedLT X]

theorem upper_bounds (h : ∀ n, y (n+1) < y n) (ρ : X → O) (k : ℕ) (K : Finset X) :
    ∃ F : Finset X, Disjoint F K ∧
      ∃ N, ∀ a ∈ Upper z y, a ≤ y N → ManyOn z ρ k F a := by
  have t : (Upper z y).Nonempty := ⟨_,0,le_rfl⟩
  have p : ∀ b ∈ Upper z y, ∃ a ∈ Upper z y, a < b := by
    rintro b ⟨j,l⟩
    exact ⟨_,⟨j+1,le_rfl⟩,(h j).trans_le l⟩
  obtain ⟨F,b,⟨N,u⟩,w⟩ := many_local z t p ρ (k+K.card)
  exact ⟨F \ K,Finset.disjoint_left.mpr (fun _ m => (Finset.mem_sdiff.mp m).2),N,
    fun a v l => many_avoid z (w a v (l.trans u))⟩

theorem window_bounds (h : ∀ n, y (n+1) < y n) (ρ : X → O) (k : ℕ) (K : Finset X) :
    ∃ F : Finset X, Disjoint F K ∧
      ∃ N, ∀ n ≥ N, ∀ a, y (n+1) ≤ a → a ≤ y n → ManyOn z ρ k F a := by
  obtain ⟨F,v,N,p⟩ := upper_bounds z h ρ k K
  exact ⟨F,v,N,fun n l a t w => p a ⟨_,t⟩
    (w.trans ((strictAnti_nat_of_succ_lt h).antitone l))⟩

#print axioms many_avoid
#print axioms upper_bounds
#print axioms window_bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
