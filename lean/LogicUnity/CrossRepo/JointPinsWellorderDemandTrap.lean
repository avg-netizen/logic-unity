import LogicUnity.CrossRepo.JointPinsWellorderDemandCut
import LogicUnity.CrossRepo.JointPinsWellorderDemandCriteria

/-!
# Finite sets of positions that detect every level between successive labels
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
local notation "labelLess" => @Limit.Less X _ (RealizeQiUniversality.initial L) (RealizeQiUniversality.root L)
local notation "validAt" => @CountableTest (RealizeQiUniversality.initial L) (RealizeQiUniversality.root L)
local notation "γ" => RealizeAbstractTables.gamma A z

variable [WellFoundedLT X]

theorem trapped (u : Falling L B W I₀) (t : WeakCopy z L y) (m : StrictMono y)
    (ρ : X → O) (k : ℕ) (K : Finset X) :
    ∃ F : Finset X, Disjoint F K ∧ ∃ N, ∀ n ≥ N, ∀ a : Height z X,
      (R).put (B n) (y (I₀ n)) ≤ a → a ≤ (R).put (B n) (y (I₀ n+1)) →
      ManyOn z ρ k F a := by
  obtain ⟨F,v,N,p⟩ := window_bounds z (y:=fun n => (R).put (B n) (y (I₀ n)))
    (drop_height z u t m) ρ k K
  refine ⟨F,v,N+1,?_⟩
  rintro (_|n) l a b c
  · omega
  exact p n (Nat.le_of_succ_le_succ l) a b (c.trans (successor_le z u t m.monotone n))

omit [WellFoundedLT X] in
theorem narrow_start (t : a < κ n) : Narrow z (κ n) 0 a := by
  apply cap_narrow z
  intro i
  exact (demand_iff z).mp ((demand_bound z t i).trans
    ((kappa_strictMono A z).monotone (Nat.sub_le n i)))

theorem labels_escape (u : Falling L B W I₀) (t : WeakCopy z L y) (m : StrictMono y)
    (d : O) : ∃ N, ∀ n ≥ N, d < y (I₀ n) := by
  obtain ⟨i,h⟩ := orbit_cofinal z d
  obtain ⟨N,q⟩ := wide_run z u t m (κ i) 0
  exact ⟨N,fun n v => lt_of_not_ge (fun e => q n v (narrow_start z (e.trans_lt h)))⟩

theorem indices_escape (u : Falling L B W I₀) (t : WeakCopy z L y) (m : StrictMono y)
    (i : ℕ) : ∃ N, ∀ n ≥ N, i < I₀ n := by
  obtain ⟨N,q⟩ := labels_escape z u t m (y i)
  exact ⟨N,fun n v => m.lt_iff_lt.mp (q n v)⟩

omit [WellFoundedLT X] in
theorem many_image (t : ManyOn z (fun _ => d) k F ((R).put G a)) :
    ∃ P ⊆ F.image (pos G), k < P.card ∧ ∀ i ∈ P, d < demand z a i := by
  obtain ⟨J,l,v,w⟩ := t
  have h := high_positions z w
  refine ⟨J.image (pos G),Finset.image_mono _ l,by rwa [positions_card h],?_⟩
  intro i p
  obtain ⟨c,b,rfl⟩ := Finset.mem_image.mp p
  rw [← need_inside z a (h b)]
  exact w c b

theorem list_trap (u : Falling L B W I₀) (t : WeakCopy z L y) (m : StrictMono y)
    (d : O) (k : ℕ) :
    ∃ r N, ∀ n ≥ N, ∃ P : Finset ℕ, P.card ≤ r ∧
      ∀ a, y (I₀ n) ≤ a → a ≤ y (I₀ n+1) →
        ∃ Q ⊆ P, k < Q.card ∧ ∀ i ∈ Q, d < demand z a i := by
  obtain ⟨F,_,N,w⟩ := trapped z u t m (fun _ => d) k ∅
  exact ⟨F.card,N,fun n l => ⟨_,Finset.card_image_le,fun a b c =>
    many_image z (w n l _ ((level_strict z _).monotone b) ((level_strict z _).monotone c))⟩⟩

#print axioms trapped
#print axioms narrow_start
#print axioms labels_escape
#print axioms indices_escape
#print axioms many_image
#print axioms list_trap

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
