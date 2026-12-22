import LogicUnity.CrossRepo.JointPinsWellorderPieceTransport
import LogicUnity.CrossRepo.JointPinsWellorderPieceAlgebra

/-!
# Restricting the completed arrows to critical indices and matching the omission maps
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
local notation "NatOrd" => ordinals z ℕ
local notation "rootName" => Limit.anchor («D»:=LS) gen₀
variable {m : ℕ}
open RealizeClosedShifts RealizeAbstractTables RealizeDyadicSlots
open CardinalGap.Ground.Segment.Rank
local notation "Sys" => RealizeClosedShifts.system L
local notation "Gen" => RealizeClosedShifts.gen L
local notation "P" => position (Subtype.val z) (Subtype.prop z)
local notation "arr" => Completion.arrow z
local notation "CAct" => RealizeClosedShifts.Active L
open RealizeLaverLists
local notation "st" => RealizeDyadicSlots.start
local notation "SC" => RealizeClosedShifts.compositions L
local notation "om" => Limit.step («D»:=LS) gen₀
local notation "routed" => fun w => Limit.relabel («D»:=LS) gen₀ (routing w)

theorem start_tip (u : CAct) : st (tip L u) = (Sys).crit u := (tip_cut L _).symm

theorem start_go (u : CAct) (n : ℕ) : st (go L u n) = (Sys).act u (st n) := by
  rw [go,start_tip,(Sys).crit_app,← RealizeQiUniversality.slot_gamma]
  rfl

noncomputable def nodes : EmbeddingAlgebra ℕ where
  «A» := CAct
  app := (Sys).app
  act := go L
  crit := tip L
  ld := (Sys).ld
  act_strictMono := by
    intro u i j l
    rw [← start_mono.lt_iff_lt,start_go,start_go]
    exact (Sys).act_strictMono _ (start_mono l)
  crit_lt := by
    intro u
    rw [← start_mono.lt_iff_lt,start_go,start_tip]
    exact (Sys).crit_lt _
  crit_fix := by
    intro u n l
    apply start_mono.injective
    rw [start_go]
    exact (Sys).crit_fix u _ (by rw [← start_tip]; exact start_mono l)
  crit_app := by
    intro u v
    apply start_mono.injective
    rw [start_tip,start_go,start_tip,(Sys).crit_app]
  act_app := by
    intro u v i
    apply start_mono.injective
    rw [start_go,start_go,start_go,start_go,(Sys).act_app]

noncomputable def nodesComp : ComposeLaws (nodes L) where
  comp := (SC).comp
  act_comp := by
    intro u v n
    change go L ((SC).comp u v) n = go L u (go L v n)
    apply start_mono.injective
    rw [start_go,start_go,start_go,(SC).act_comp]
  crit_comp := by
    intro u v
    change tip L ((SC).comp u v) = min (tip L u) (tip L v)
    apply start_mono.injective
    rw [start_mono.monotone.map_min,start_tip,start_tip,start_tip,(SC).crit_comp]

theorem nodesLaver : Laver (nodes L) (nodesComp L) :=
  let l := RealizeQiUniversality.laws L
  ⟨l.assoc,l.left,l.right,l.braid⟩

theorem same_word (i : ℕ) :
    (uWord (nodes L) Gen i : CAct) = uWord Sys Gen i := by
  induction i with
  | zero => rfl
  | succ i h => exact congrArg ((Sys).app Gen) h

theorem nodes_match : Matches («B»:=LS) (E:=nodes L) gen₀ Gen := by
  intro i n
  change go L (uWord (nodes L) Gen i) n = om i n
  apply start_mono.injective
  rw [same_word,start_go]
  exact ((Limit.dyadic L).eqn i n).symm

#print axioms start_tip
#print axioms start_go
#print axioms nodes
#print axioms nodesComp
#print axioms nodesLaver
#print axioms same_word
#print axioms nodes_match

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
