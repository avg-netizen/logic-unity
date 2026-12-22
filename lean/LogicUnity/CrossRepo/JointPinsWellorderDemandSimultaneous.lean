import LogicUnity.CrossRepo.JointPinsWellorderDemandDiagonal
import LogicUnity.CrossRepo.JointPinsWellorderDemandExceptions

/-!
# An infinite set of fixed positions with simultaneously cofinal demands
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

def Unbounded (y : ℕ → Height z X) : Set X :=
  {c | ∀ d : O, ∃ n, d < need z (y n) c}

theorem late (b : c ∈ Unbounded z y) (N : ℕ) (d : O) :
    ∃ n ≥ N, d < need z (y n) c := by
  induction N generalizing d with
  | zero =>
    obtain ⟨n,q⟩ := b d
    exact ⟨_,Nat.zero_le _,q⟩
  | succ N ih =>
    obtain ⟨n,l,v⟩ := ih (max d (need z (y N) c))
    rcases l.eq_or_lt with rfl|q
    · exact ((le_max_right ..).not_gt v).elim
    exact ⟨_,q,(le_max_left ..).trans_lt v⟩

theorem high_tail (u : Tame z y) (b : c ∈ Unbounded z y) (d : O) :
    ∃ N, ∀ n ≥ N, d < need z (y n) c := by
  obtain ⟨i,r⟩ := u c
  obtain ⟨j,p,q⟩ := late z b i d
  exact ⟨j,fun n w => q.trans_le (r j p n w)⟩

theorem common_tail (u : Tame z y) (v : ∀ c ∈ F, c ∈ Unbounded z y) (ρ : X → O) :
    ∃ N, ∀ n ≥ N, ∀ c ∈ F, ρ c < need z (y n) c := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert c F _ ih =>
    obtain ⟨i,w⟩ := high_tail z u (v c (Finset.mem_insert_self ..)) (ρ c)
    obtain ⟨j,t⟩ := ih (fun _ h => v _ (Finset.mem_insert_of_mem h))
    refine ⟨max i j,fun n b x l => ?_⟩
    rcases Finset.mem_insert.mp l with rfl|l
    · exact w n ((le_max_left ..).trans b)
    exact t n ((le_max_right ..).trans b) x l

variable [WellFoundedLT X]

theorem infinitely_many (h : ∀ n, y (n+1) < y n) : (Unbounded z y).Infinite := by
  classical
  intro t
  have p (c : X) : ∃ d : O, c ∉ t.toFinset → ∀ n, need z (y n) c ≤ d := by
    by_cases l : c ∈ Unbounded z y
    · exact ⟨origin,fun q => (q (t.mem_toFinset.mpr l)).elim⟩
    unfold Unbounded at l
    simp only [Set.mem_setOf_eq] at l
    push Not at l
    obtain ⟨d,e⟩ := l
    exact ⟨d,fun _ => e⟩
  choose ρ b using p
  obtain ⟨f,w⟩ := keep_on z (K:=t.toFinset) (ρ:=ρ) y (fun i c u => b c u i)
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt (α:=O))).false ⟨f,fun i => w _ _ (h i)⟩

theorem simultaneous (h : ∀ n, y (n+1) < y n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ s : Set X, s.Infinite ∧
      ∀ F : Finset X, (∀ c ∈ F, c ∈ s) → ∀ ρ : X → O,
        ∃ N, ∀ n ≥ N, ∀ c ∈ F, ρ c < need z (y (f n)) c := by
  obtain ⟨f,w,u⟩ := tame_subsequence z y
  have l (n) : (y ∘ f) (n+1) < (y ∘ f) n :=
    strictAnti_nat_of_succ_lt h (w (Nat.lt_succ_self n))
  exact ⟨f,w,_,infinitely_many z l,fun _ v => common_tail z u v⟩

#print axioms late
#print axioms high_tail
#print axioms common_tail
#print axioms infinitely_many
#print axioms simultaneous

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
