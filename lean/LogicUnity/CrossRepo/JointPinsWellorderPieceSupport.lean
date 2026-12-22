import LogicUnity.CrossRepo.JointPinsWellorderPieceRead

/-!
# The intrinsic generating demand has exactly the support of the critical predilator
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

theorem support_read (s : State X) :
    support z (read z s) = @Limit.active X _ LS gen₀ s := by
  ext c
  rw [support,Set.Finite.mem_toFinset,Set.mem_setOf_eq,Limit.mem_active,read]
  by_cases l : c ∈ s.1
  · rw [need_inside z _ l,and_iff_right l,Limit.Care]
    apply not_congr
    change demand z ((γ) s.2) (pos s.1 c) = _ ↔ _
    rw [show origin = (⟨0,(kappa_pos z 0).trans (κ 0).prop⟩ : O) by rfl,
      demand_eq_zero,← gamma_move z L,← gamma_move z L]
    exact (RealizeAbstractTables.strict A z).injective.eq_iff
  simp [l,need_outside z _ l]

theorem support_point (a : obj X) :
    support z (point z L a) = (Limit.supp a).map (pinAt X).toEmbedding :=
  (support_read z L _).trans (Limit.pinned a).symm

noncomputable def weight (a : obj X) (c : X) := need z (point z L a) (pinAt X c)

theorem weight_active (a : obj X) (c : X) :
    weight z L a c ≠ origin ↔ c ∈ Limit.supp a := by
  rw [Limit.mem_supp,← support_read z L,support,Set.Finite.mem_toFinset]
  rfl

theorem weight_map (e : X ↪o Y) (a : obj X) (x : X) :
    weight z L (rename₀ e a) (e x) = weight z L a x := by
  rw [weight,point_map,← Limit.widen_pin,need_push]
  rfl

theorem weight_off (e : X ↪o Y) (a : obj X) {c : Y} (u : c ∉ Set.range e) :
    weight z L (rename₀ e a) c = origin := by
  by_contra t
  have p := (weight_active z L _ _).mp t
  rw [Limit.supp_natural] at p
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp p
  exact u ⟨x,rfl⟩

#print axioms support_read
#print axioms support_point
#print axioms weight_active
#print axioms weight_map
#print axioms weight_off

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
