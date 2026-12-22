import LogicUnity.CrossRepo.JointPinsWellorderPieceNormal
import LogicUnity.CrossRepo.JointPinsWellorderPieceShape

/-!
# The fragment at cap m with k exceptions is complete through arity m plus k
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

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
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb)
variable (L : Leveled)
local notation "γ" => RealizeAbstractTables.gamma A z
local notation "LS" => RealizeQiUniversality.initial L
local notation "gen₀" => RealizeQiUniversality.root L
local notation "raw" => Limit.RawName («D»:=LS) gen₀
local notation "obj" => Limit.Obj («D»:=LS) gen₀
local notation "lt₀" => @Limit.Less X _ LS gen₀
local notation "rename₀" => Limit.relabel («D»:=LS) gen₀
local notation "cp" => @Limit.pred LS gen₀

theorem weight_at (a : obj X) (l : x ∈ Limit.supp a) :
    weight z L a x = demand z (trace z L a) (pos (Limit.supp a) x) := by
  rw [weight_formula,profile,if_pos l]

theorem weight_bound (a : obj X) (l : x ∈ Limit.supp a) :
    weight z L a x ≤ κ ((Limit.supp a).card - pos (Limit.supp a) x) := by
  rw [weight_at z L a l]
  exact demand_bound z (trace_small z L a) _

theorem excess_early (a : obj X) (m : ℕ) (u : x ∈ excess z L (κ m) a) :
    pos (Limit.supp a) x < (Limit.supp a).card - m := by
  obtain ⟨l,p⟩ := Finset.mem_filter.mp u
  have h := (kappa_strictMono A z).lt_iff_lt.mp (p.trans_le (weight_bound z L a l))
  omega

theorem arity_bound (a : obj X) (m : ℕ) :
    (excess z L (κ m) a).card ≤ (Limit.supp a).card - m := by
  let F := Limit.supp a
  let G := excess z L (κ m) a
  have r : G ⊆ F := Finset.filter_subset ..
  have h : G.image (pos F) ⊆ Finset.range (F.card-m) := by
    intro i t
    obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp t
    exact Finset.mem_range.mpr (excess_early z L a m l)
  exact (positions_card r).symm.trans_le
    ((Finset.card_le_card h).trans_eq (Finset.card_range _))

theorem complete (a : obj X) {m : ℕ} (h : (Limit.supp a).card ≤ m+k) :
    (excess z L (κ m) a).card ≤ k := (arity_bound z L a m).trans (by omega)

noncomputable def forget (d : O) (k : ℕ) (X : Type) [LinearOrder X] :
    Part z L d k X ↪o obj X := OrderEmbedding.subtype _

theorem forget_pass (e : X ↪o Y) (a : Part z L d k X) :
    forget z L d k Y (pass z L d k e a) = rename₀ e (forget z L d k X a) := rfl

theorem full_finite [Fintype X] {m : ℕ} (h : Fintype.card X ≤ m+k) :
    Function.Bijective (forget z L (κ m) k X) :=
  ⟨(forget z L _ _ _).injective,fun a =>
    ⟨⟨a,complete z L a ((Finset.card_le_univ _).trans h)⟩,rfl⟩⟩

theorem all_names (a : obj X) (k : ℕ) :
    ∃ m, ∀ n ≥ m, a ∈ Set.range (forget z L (κ n) k X) := by
  exact ⟨(Limit.supp a).card,fun n h =>
    ⟨⟨a,complete z L a (h.trans (Nat.le_add_right n k))⟩,rfl⟩⟩

#print axioms weight_at
#print axioms weight_bound
#print axioms excess_early
#print axioms arity_bound
#print axioms complete
#print axioms forget
#print axioms forget_pass
#print axioms full_finite
#print axioms all_names

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
