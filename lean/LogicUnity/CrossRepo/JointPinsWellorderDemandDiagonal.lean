import LogicUnity.CrossRepo.JointPinsWellorderDemandEscape

/-!
# A single subsequence eventually monotone in every intrinsic demand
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

theorem diagonal (a : ℕ → ℕ → O) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, ∀ i ≥ n, ∀ j ≥ i, a n (f i) ≤ a n (f j) := by
  choose g t using fun n (h : ℕ ↪o ℕ) =>
    wellQuasiOrdered_le.exists_monotone_subseq (fun i => a n (h i))
  let b := Nat.rec (motive:=fun _ => ℕ ↪o ℕ) (OrderEmbedding.ofStrictMono id strictMono_id)
    (fun n h => (g n h).trans h)
  let f := fun n => b (n+1) n
  have l : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun n => (b (n+1)).strictMono ?_
    exact (Nat.lt_succ_self _).trans_le ((g (n+1) _).strictMono.id_le (n+1))
  have p (n i) (u : n ≤ i) (k) : ∃ j, b (i+1) k = b (n+1) j := by
    induction i, u using Nat.le_induction generalizing k with
    | base => exact ⟨k,rfl⟩
    | succ i _ ih => exact ih (g (i+1) _ k)
  refine ⟨f,l,fun n i u j v => ?_⟩
  obtain ⟨k,h⟩ := p n i u i
  obtain ⟨k',h'⟩ := p n j (u.trans v) j
  have w : b (n+1) k ≤ b (n+1) k' := by rw [← h,← h']; exact l.monotone v
  change a n (b (i+1) i) ≤ a n (b (j+1) j)
  rw [h,h']
  exact t n (b n) k k' ((b (n+1)).le_iff_le.mp w)

def Tame (y : ℕ → Height z X) :=
  ∀ c, ∃ n, ∀ i ≥ n, ∀ j ≥ i, need z (y i) c ≤ need z (y j) c

theorem tame_subsequence (y : ℕ → Height z X) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tame z (y ∘ f) := by
  let s := ⋃ n, {c | need z (y n) c ≠ origin}
  have u (c) (t : c ∉ s) (i) : need z (y i) c = origin :=
    Classical.byContradiction fun h => t (Set.mem_iUnion.mpr ⟨i,h⟩)
  by_cases h : s.Nonempty
  · have p : s.Countable := Set.countable_iUnion fun n => (need_finite z (y n)).countable
    obtain ⟨x,r⟩ := p.exists_eq_range h
    obtain ⟨f,w,d⟩ := diagonal (fun n i => need z (y i) (x n))
    refine ⟨f,w,fun c => ?_⟩
    by_cases l : c ∈ s
    · obtain ⟨n,rfl⟩ := (show c ∈ Set.range x by rwa [← r])
      exact ⟨n,d n⟩
    exact ⟨0,fun _ _ _ _ => (u c l _).trans_le (u c l _).symm.le⟩
  exact ⟨id,strictMono_id,fun c => ⟨0,fun _ _ _ _ =>
    (u c (fun m => h ⟨c,m⟩) _).trans_le (u c (fun m => h ⟨c,m⟩) _).symm.le⟩⟩

#print axioms diagonal
#print axioms tame_subsequence

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
