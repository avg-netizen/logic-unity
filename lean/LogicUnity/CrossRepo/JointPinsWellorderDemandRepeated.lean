import LogicUnity.CrossRepo.JointPinsWellorderDemandPull
import LogicUnity.CrossRepo.JointPinsWellorderCoreSuccessor

/-!
# Repeated critical gaps recover one bounded-width witness independent of the test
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

theorem cost_after (a : O) (i : ℕ) :
    demand z (Windows.after (ho:=ho) a) i ≤ demand z a i := by
  have h := (demand_iff z (a:=a) (n:=i)).mp le_rfl
  rw [demand_iff,depth_origin]
  rw [depth_origin] at h
  obtain ⟨p,l,g,w⟩ := h
  exact ⟨p,l,_,(Value.after (D i) (g:=g) w)⟩

theorem move_inside (l : a < b) (u : a ≤ p) (v : p ≤ b) (t : Narrow z d k p) :
    ∃ q, a < q ∧ q ≤ b ∧ Narrow z d k q := by
  rcases u.eq_or_lt with rfl|e
  · exact ⟨_,before_after (ho:=ho) _,after_le (ho:=ho) l,
      fun F h => t F (fun i m => (h i m).trans_le (cost_after z a i))⟩
  exact ⟨_,e,v,t⟩

def Repeated (y : ℕ → O) :=
  ∀ i N : ℕ, ∃ j ≥ N, ∃ n : ℕ,
    ((U) 0)^[n] (y i) ≤ y j ∧ y (j+1) ≤ ((U) 0)^[n] (y (i+1))

theorem pull_range (l : ((U) 0)^[n] a ≤ p) (v : p ≤ ((U) 0)^[n] b)
    (u : b < κ i) (t : ∀ Q ⊆ (Finset.range i).image (· + n),
      (∀ j ∈ Q, d < demand z p j) → Q.card ≤ k) :
    ∃ q, a ≤ q ∧ q ≤ b ∧ Narrow z d k q := by
  obtain ⟨q,e,h,w⟩ := pull_many z l v
  refine ⟨q,e,h,fun F m => ?_⟩
  have r : F ⊆ Finset.range i := by
    intro j g
    refine Finset.mem_range.mpr (lt_of_not_ge fun s => ?_)
    have c := m j g
    rw [demand_finite z (h.trans_lt u) s] at c
    exact (show (0 : Ordinal) ≤ d.val from bot_le).not_gt c
  have f : Function.Injective (fun j : ℕ => j + n) := fun _ _ a => Nat.add_right_cancel a
  rw [← Finset.card_image_of_injective F f]
  refine t _ (Finset.image_mono _ r) ?_
  intro j b
  obtain ⟨x,g,rfl⟩ := Finset.mem_image.mp b
  exact (m x g).trans_le (w x)

theorem repeated_iff (m : StrictMono y) (p : Repeated z y) :
    Tests z y ↔ NarrowGaps z y := by
  refine ⟨?_,tests_of_gaps z⟩
  rintro ⟨d,k,t⟩
  refine ⟨d,k,fun i => ?_⟩
  obtain ⟨r,u⟩ := orbit_cofinal z (y (i+1))
  obtain ⟨N,g⟩ := t r
  obtain ⟨j,l,n,w,v⟩ := p i N
  obtain ⟨a,e,b,s⟩ := g j l ((Finset.range r).image (· + n))
    (Finset.card_image_le.trans (Finset.card_range r).le)
  obtain ⟨q,x,c,h⟩ := pull_range z (w.trans e) (b.trans v) u s
  exact move_inside z (m (Nat.lt_succ_self _)) x c h

#print axioms cost_after
#print axioms move_inside
#print axioms pull_range
#print axioms repeated_iff

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
