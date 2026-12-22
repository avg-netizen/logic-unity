import LogicUnity.CrossRepo.JointPinsWellorderDemandRestrict

/-!
# A fixed coordinate must carry cofinal demands along a descent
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

variable [WellFoundedLT X]

theorem bounded_order (ρ : X → O) :
    WellFoundedLT {a : Height z X // need z a ≤ ρ} := by
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨y,h⟩
  obtain ⟨f,t⟩ := realize_on z (fun i => (y i).val) (fun i => (y i).prop)
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt (α:=O))).false ⟨f,fun i => t _ _ (h i)⟩

theorem forced {y : ℕ → Height z X} (h : ∀ n, y (n+1) < y n) :
    ∃ c, ∀ d : O, ∃ n, d < need z (y n) c := by
  by_contra! q
  choose ρ p using q
  obtain ⟨f,t⟩ := realize_on z (ρ:=ρ) y (fun n x => p x n)
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt (α:=O))).false ⟨f,fun i => t _ _ (h i)⟩

theorem forced_late {y : ℕ → Height z X} (h : ∀ n, y (n+1) < y n) :
    ∃ c, ∀ N, ∀ d : O, ∃ n ≥ N, d < need z (y n) c := by
  obtain ⟨c,t⟩ := forced z h
  refine ⟨c,fun N d => ?_⟩
  induction N generalizing d with
  | zero =>
    obtain ⟨n,q⟩ := t d
    exact ⟨_,Nat.zero_le _,q⟩
  | succ N ih =>
    obtain ⟨n,l,v⟩ := ih (max d (need z (y N) c))
    rcases l.eq_or_lt with rfl|q
    · exact ((le_max_right ..).not_gt v).elim
    exact ⟨_,q,(le_max_left ..).trans_lt v⟩

theorem cofinal_subsequence {y : ℕ → Height z X} (h : ∀ n, y (n+1) < y n) :
    ∃ c, ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, κ i < need z (y (f i)) c := by
  obtain ⟨c,t⟩ := forced_late z h
  choose p l r using t
  let f := Nat.rec (motive:=fun _ => ℕ) (p 0 (κ 0)) (fun i n => p (n+1) (κ (i+1)))
  exact ⟨c,f,strictMono_nat_of_lt_succ (fun i => l (f i+1) _),
    fun i => by cases i with
    | zero => exact r 0 _
    | succ i => exact r (f i+1) _⟩

#print axioms bounded_order
#print axioms forced
#print axioms forced_late
#print axioms cofinal_subsequence

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
