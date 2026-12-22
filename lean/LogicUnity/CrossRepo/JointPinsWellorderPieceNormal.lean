import LogicUnity.CrossRepo.JointPinsWellorderPieceAxis

/-!
# Normality, natural inclusions and collapse orders of the demand fragments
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
local notation "pin" => Limit.axis («D»:=LS) gen₀

theorem axis_in (x : X) :
    (excess z L d (pin x)).card ≤ k ↔ κ 0 ≤ d ∨ 0 < k := by
  by_cases h : κ 0 ≤ d
  · have t : excess z L d (pin x) = ∅ := by
      ext c
      simp only [Finset.notMem_empty,iff_false]
      intro w
      obtain ⟨u,v⟩ := Finset.mem_filter.mp w
      rw [Limit.axis_supp] at u
      rw [Finset.mem_singleton.mp u,axis_weight] at v
      exact h.not_gt v
    simp [t,h]
  rw [low_excess z L (lt_of_not_ge h),Limit.axis_supp,Finset.card_singleton]
  exact ⟨fun t => Or.inr t,fun t => t.resolve_left h⟩

variable (v : kappa (universeAlgebra ho) z 0 ≤ d ∨ 0 < k)

noncomputable def axis (x : X) : Part z L d k X :=
  ⟨pin x,(axis_in z L x).mpr v⟩

theorem axis_strict : StrictMono (axis z L (X:=X) v) :=
  fun _ _ t => Limit.axis_strict gen₀ t

theorem axis_map (e : X ↪o Y) (x : X) : pass z L d k e (axis z L v x) = axis z L v (e x) :=
  Subtype.ext (Limit.axis_map gen₀ e x)

theorem normal (a : Part z L d k X) (x : X) :
    a < axis z L v x ↔ ∀ c ∈ (pred z L d k).supp a, c < x := Limit.normal a.val x

theorem initial_range (e : X ↪o Y) (x : Y) (t : ∀ c, c ∈ Set.range e ↔ c < x)
    (a : Part z L d k Y) : a ∈ Set.range (pass z L d k e) ↔ a < axis z L v x := by
  rw [normal]
  refine ⟨?_,fun h => restrict_support z L e a (fun c u => (t c).mpr (h c u))⟩
  rintro ⟨b,rfl⟩ c h
  exact (t c).mp ((pred z L d k).supp_mem_range_of_map e b h)

theorem psi [WellFoundedLT X] (d : O) (k : ℕ) :
    WellFoundedLT (RnDilatorIteratedCollapse.Psi X (pred z L d k)) :=
  RnDilatorIteratedCollapse.psi_wellFounded X (dilator z L d k)

#print axioms axis_in
#print axioms axis
#print axioms axis_strict
#print axioms axis_map
#print axioms normal
#print axioms initial_range
#print axioms psi

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
