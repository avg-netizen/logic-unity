import LogicUnity.CrossRepo.JointPinsWellorderPieceSupport
import LogicUnity.CrossRepo.JointPinsWellorderPieceCompress
import LogicUnity.CrossRepo.JointPinsWellorderCoreCardAnchor

/-!
# Canonical levels of critical names without assuming erasure inside the critical algebra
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

noncomputable def trace (a : obj X) : O := label z (point z L a)

theorem trace_map (e : X ↪o Y) (a : obj X) : trace z L (rename₀ e a) = trace z L a := by
  rw [trace,point_map,label_push]
  rfl

theorem point_canonical (a : obj X) :
    (ordinals z (Room X)).put ((Limit.supp a).map (pinAt X).toEmbedding) (trace z L a) =
    point z L a := by
  rw [← support_point,trace,label_ok]

theorem on_support (a : obj X) :
    point z L a = (heights z).push (pinAt X) ((R).put (Limit.supp a) (trace z L a)) := by
  rw [Insertion.push_put,point_canonical]

theorem point_small (a : obj X) : point z L a < threshold z (Room X) 0 := by
  rw [point,read,below_threshold,← gamma_orbit z L]
  exact RealizeAbstractTables.strict A z (Limit.rep a).prop.1

theorem trace_small (a : obj X) : trace z L a < κ (Limit.supp a).card := by
  have h := label_small z (point_small z L a)
  rwa [support_point,Finset.card_map] at h

theorem weight_formula (a : obj X) : weight z L a = profile z (Limit.supp a) (trace z L a) := by
  funext x
  rw [weight,on_support,need_push,need_put]

theorem same_support {a b : obj X} (v : Limit.supp a = Limit.supp b) :
    a < b ↔ trace z L a < trace z L b := by
  rw [← (point_strict z L).lt_iff_lt,← point_canonical,← point_canonical z L b,v,put_lt]

theorem same_name {a b : obj X} (v : Limit.supp a = Limit.supp b) :
    a = b ↔ trace z L a = trace z L b := by
  refine ⟨fun l => l ▸ rfl,fun t => (point_strict z L).injective ?_⟩
  rw [← point_canonical,← point_canonical z L b,v,t]

#print axioms trace
#print axioms trace_map
#print axioms point_canonical
#print axioms on_support
#print axioms point_small
#print axioms trace_small
#print axioms weight_formula
#print axioms same_support
#print axioms same_name

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
