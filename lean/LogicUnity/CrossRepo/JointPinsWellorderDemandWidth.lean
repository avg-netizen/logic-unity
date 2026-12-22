import LogicUnity.CrossRepo.JointPinsWellorderDemandBarrier
import LogicUnity.CrossRepo.JointPinsWellorderCoreRunStages
import LogicUnity.CrossRepo.JointPinsWellorderCoreWeakWords

/-!
# Counting exceptional depths in a critical label by reading its support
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
open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled} {y : ℕ → Set.Iio o}
variable {B : ℕ → Finset X} {W : ℕ → List ℕ} {I₀ : ℕ → ℕ}
local notation "labelLess" => @Limit.Less X _ (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "γ" => RealizeAbstractTables.gamma A z

def Narrow (d : O) (k : ℕ) (a : O) :=
  ∀ T : Finset ℕ, (∀ i ∈ T, d < demand z a i) → T.card ≤ k

def FiniteWidth (y : ℕ → O) := ∃ d k, ∀ i, Narrow z d k (y i)

theorem pos_injective (F : Finset X) : Set.InjOn (pos F) (↑F : Set X) := by
  intro a u b v h
  rcases lt_trichotomy a b with l|e|l
  · exact ((pos_less u l).ne h).elim
  · exact e
  exact ((pos_less v l).ne h.symm).elim

theorem high_positions (h : ∀ c ∈ F, ρ c < need z ((R).put G a) c) : F ⊆ G := by
  intro c p
  by_contra t
  have v := h c p
  rw [need_outside z a t] at v
  exact (show (0 : Ordinal) ≤ (ρ c).val from bot_le).not_gt v

theorem positions_card (h : F ⊆ G) : (F.image (pos G)).card = F.card :=
  Finset.card_image_of_injOn ((pos_injective G).mono (show (↑F : Set X) ⊆ ↑G from h))

theorem narrow_put (h : Narrow z d k a) (G : Finset X) :
    Few z (fun _ => d) k ((R).put G a) := by
  intro F u
  have t := high_positions z u
  rw [← positions_card t]
  apply h
  intro i p
  obtain ⟨c,l,rfl⟩ := Finset.mem_image.mp p
  rw [← need_inside z _ (t l)]
  exact u c l

theorem cap_narrow (h : ∀ i, AtDepth z d i a) : Narrow z d 0 a := by
  intro F g
  by_contra! v
  obtain ⟨i,t⟩ := Finset.card_pos.mp v
  exact ((demand_iff z).mpr (h i)).not_gt (g i t)

theorem width_of_oneCap (h : OneCap z y) : FiniteWidth z y := by
  obtain ⟨d,u⟩ := h
  exact ⟨d,0,fun i => cap_narrow z (fun n => u n i)⟩

theorem drop_height (u : Falling L B W I₀) (t : WeakCopy z L y) (m : StrictMono y) (n : ℕ) :
    (R).put (B (n+1)) (y (I₀ (n+1))) < (R).put (B n) (y (I₀ n)) := by
  rw [← put_word z (u.paths n),put_lt]
  exact (m (u.drops n)).trans_le (t.word z _ _)

theorem wide_run [WellFoundedLT X] (u : Falling L B W I₀) (t : WeakCopy z L y)
    (m : StrictMono y) (d : O) (k : ℕ) :
    ∃ N, ∀ n ≥ N, ¬ Narrow z d k (y (I₀ n)) := by
  obtain ⟨N,w⟩ := eventually_wide z (y:=fun n => (R).put (B n) (y (I₀ n)))
    (drop_height z u t m) (fun _ => d) k
  refine ⟨N,fun n l h => ?_⟩
  obtain ⟨F,p,q⟩ := w n l
  exact p.not_ge (narrow_put z h _ F q)

#print axioms pos_injective
#print axioms high_positions
#print axioms positions_card
#print axioms narrow_put
#print axioms cap_narrow
#print axioms width_of_oneCap
#print axioms drop_height
#print axioms wide_run

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
