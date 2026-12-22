import LogicUnity.CrossRepo.JointPinsWellorderPieceArity

/-!
# A natural order embedding into the original input's internal levels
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

noncomputable def level (a : obj X) : Height z X :=
  (R).put (Limit.supp a) (trace z L a)

theorem pin_level (a : obj X) :
    (heights z).push (pinAt X) (level z L a) = point z L a := (on_support z L a).symm

theorem level_strict' : StrictMono (level z L (X:=X)) := by
  intro a b h
  apply (height_push z (pinAt X)).lt_iff_lt.mp
  rw [pin_level,pin_level]
  exact point_strict z L h

theorem level_weight (a : obj X) : need z (level z L a) = weight z L a := by
  rw [level,need_put,weight_formula]

theorem level_supp (a : obj X) : support z (level z L a) = Limit.supp a := by
  ext x
  rw [support,Set.Finite.mem_toFinset,Set.mem_setOf_eq,level_weight,weight_active]

theorem level_trace (a : obj X) : label z (level z L a) = trace z L a := by
  symm
  apply label_unique
  rw [level_supp]
  rfl

theorem level_map (e : X ↪o Y) (a : obj X) :
    level z L (rename₀ e a) = (heights z).push e (level z L a) := by
  rw [level,level,Insertion.push_put,Limit.supp_natural,trace_map,Finset.map_eq_image]
  rfl

theorem level_low (a : obj X) : level z L a < threshold z X 0 :=
  (below_threshold z _ _).mpr (trace_small z L a)

#print axioms level
#print axioms pin_level
#print axioms level_strict'
#print axioms level_weight
#print axioms level_supp
#print axioms level_trace
#print axioms level_map
#print axioms level_low

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
