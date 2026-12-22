import LogicUnity.CrossRepo.JointPinsWellorderPieceNodes

/-!
# The intrinsic action on natural-number names agrees with every rank interpretation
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

noncomputable def operate : CAct → obj ℕ → obj ℕ := (nodes_match L).exchange.act

theorem operate_base (u : CAct) (i : ℕ) : operate L u (rootName i) = rootName (go L u i) :=
  (nodes_match L).exchange.base _ _

theorem operate_strict (u : CAct) : StrictMono (operate L u) :=
  (nodes_match L).exchange.mono (nodes L).act_strictMono u

theorem operate_app (u v : CAct) (x : obj ℕ) :
    operate L ((Sys).app u v) (operate L u x) = operate L u (operate L v x) :=
  (nodes_match L).act_app _ _ _

theorem operate_comp (u v : CAct) (x : obj ℕ) :
    operate L ((SC).comp u v) x = operate L u (operate L v x) :=
  (nodes_match L).act_comp (nodesLaver L) _ _ _

theorem operate_first (u : CAct) : RealizeLaverLists.First (operate L u) (rootName (tip L u)) :=
  ⟨(nodes_match L).act_fix u,(nodes_match L).act_crit u⟩

theorem as_transfer (w : List ℕ) (u : CAct) :
    traverse (Stages.maps («D»:=nodes L) Gen) w u = transfer L w u := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [traverse,ih,transfer]
    exact congrArg (fun g => (Sys).app g (transfer L w u)) (same_word L i)

theorem operate_word (u : CAct) (x : obj ℕ) (h : (routed) w x = rootName i) :
    (routed) w (operate L u x) = rootName (go L (transfer L w u) i) := by
  rw [← as_transfer]
  exact (nodes_match L).exchange.value (n:=i) (w:=w) u h

theorem decode_word (w : List ℕ) (x : obj ℕ) :
    decode z L ((routed) w x) = routeAt w (decode z L x) := by
  induction w with
  | nil =>
    change decode z L (rename₀ (idEmb ℕ) x) = _
    rw [Limit.relabel_id]
    rfl
  | cons i w ih =>
    have p : (routed) (i::w) x = rename₀ (skipEmb i) ((routed) w x) :=
      Limit.relabel_comp (skipEmb i) (routing w) x
    rw [p,decode_skip,ih]
    rfl

theorem decode_act (u : CAct) (x : obj ℕ) :
    decode z L (operate L u x) = (A).act (arr u) (decode z L x) := by
  obtain ⟨w,i,h⟩ := reaches_point gen₀ x
  have t : routeAt w (decode z L x) = (γ) i := by
    rw [← decode_word,h,decode_anchor]
  apply (Windows.ground_increasing z w).injective
  rw [← decode_word,operate_word L u x h,decode_anchor,transfer_go z L u t]

include z in
theorem operate_skip (i : ℕ) (x : obj ℕ) :
    operate L (uWord Sys Gen i) x = rename₀ (skipEmb i) x := by
  apply (decode_strict z L).injective
  rw [decode_act,decode_skip,← u_eval,Completion.term_lift,u_eval]

include z in
theorem natural_wf : WellFoundedLT (obj ℕ) :=
  ⟨(decode_strict z L).wellFoundedLT.wf⟩

#print axioms operate_base
#print axioms operate_strict
#print axioms operate_app
#print axioms operate_comp
#print axioms operate_first
#print axioms as_transfer
#print axioms operate_word
#print axioms decode_word
#print axioms decode_act
#print axioms operate_skip
#print axioms natural_wf

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
