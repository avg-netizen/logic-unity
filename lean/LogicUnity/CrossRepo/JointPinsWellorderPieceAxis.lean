import LogicUnity.CrossRepo.JointPinsWellorderPieceDilator

/-!
# The first positive weight and the critical axis in every fragment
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

theorem cost_low (t : d < κ 0) (a : O) (n : ℕ) :
    demand z a n ≤ d ↔ demand z a n = origin :=
  ((demand_iff z).trans (depth_silent z t n)).trans (demand_eq_zero z a n).symm

theorem low_weight (t : d < κ 0) (a : obj X) (x : X) :
    weight z L a x ≤ d ↔ weight z L a x = origin := by
  obtain ⟨F,i,l⟩ := (ordinals z (Room X)).full (point z L a)
  rw [weight,← l]
  by_cases c : pinAt X x ∈ F
  · rw [need_inside z _ c]
    exact cost_low z t _ _
  rw [need_outside z _ c]
  exact iff_of_true (show (0 : Ordinal) ≤ d.val from bot_le) rfl

theorem low_excess (t : d < κ 0) (a : obj X) : excess z L d a = Limit.supp a := by
  ext c
  rw [excess_mem,← weight_active z L,← not_le,low_weight z L t]

theorem point_direct {s : State X} (h : Limit.Bounded («D»:=LS) gen₀ s) :
    point z L (Limit.direct h) = (heights z).push (pinAt X) (read z s) :=
  (point_name z L (Limit.directRaw h)).trans (read_map z (pinAt X) s)

theorem weight_direct {s : State X} (h : Limit.Bounded («D»:=LS) gen₀ s) (v : x ∈ s.1) :
    weight z L (Limit.direct h) x = demand z ((γ) s.2) (pos s.1 x) := by
  rw [weight,point_direct,need_push,read,need_inside z _ v]

theorem axis_weight (x : X) : weight z L (pin x) x = κ 0 := by
  have t : x ∈ (Limit.single («D»:=LS) gen₀ x).1 := Finset.mem_singleton_self x
  apply le_antisymm
  · have e : pos ({x} : Finset X) x = 0 := by simp [pos]
    rw [Limit.axis,weight_direct z L _ t]
    change demand z ((γ) (kappa LS gen₀ 0)) (pos ({x} : Finset X) x) ≤ κ 0
    rw [Full.at_zero L,e]
    exact (demand_iff z).mpr (show FromBelow z (κ 0) ((γ) 0) from
      ⟨_,le_rfl,Generates.refl z _⟩)
  by_contra! e
  exact ((weight_active z L (pin x) x).mpr (by rw [Limit.axis_supp]; simp))
    ((low_weight z L e _ _).mp le_rfl)

#print axioms cost_low
#print axioms low_weight
#print axioms low_excess
#print axioms point_direct
#print axioms weight_direct
#print axioms axis_weight

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
