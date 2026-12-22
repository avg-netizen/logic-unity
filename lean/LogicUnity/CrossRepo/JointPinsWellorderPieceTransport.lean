import LogicUnity.CrossRepo.JointPinsWellorderPieceAll
import LogicUnity.CrossRepo.JointPinsWellorderDirectSlots

/-!
# Transport of critical points and their inverse images by completed arrows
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

noncomputable def tip (u : CAct) : ℕ :=
  RealizeDyadicSlots.level (RealizeClosedShifts.cut u)

theorem tip_cut (u : CAct) : RealizeClosedShifts.cut u = RealizeDyadicSlots.start (tip L u) := by
  obtain ⟨w,v⟩ := u.prop.1
  obtain ⟨n,h⟩ := (v.first (first_cut u)).exists
  rw [tip,← h,← mark_top,level_mark,mark_top]

theorem tip_at (u : CAct) : (A).crit (arr u) = (γ) (tip L u) := by
  rw [Completion.arrow_crit,tip_cut,← RealizeQiUniversality.slot_gamma]
  change P (RealizeClosedShifts.cut (term Sys Gen (AppDyadicCritical.dyadic (tip L u)))) = _
  rw [← Completion.arrow_crit,Completion.term_lift]
  rfl

noncomputable def go (u : CAct) (i : ℕ) : ℕ :=
  tip L ((Sys).app u (term Sys Gen (AppDyadicCritical.dyadic i)))

theorem gamma_go (u : CAct) (i : ℕ) : (A).act (arr u) ((γ) i) = (γ) (go L u i) := by
  rw [go,← tip_at,Completion.application,Completion.term_lift,(A).crit_app]
  rfl

noncomputable def transfer : List ℕ → CAct → CAct
  | [],u => u
  | i :: w,u => (Sys).app (uWord Sys Gen i) (transfer w u)

theorem transfer_step (u : CAct) (i : ℕ) (w : List ℕ) :
    arr (transfer L (i::w) u) = (A).app (D i) (arr (transfer L w u)) := by
  rw [transfer,Completion.application,← u_eval,Completion.term_lift,u_eval]

theorem transfer_act (u : CAct) (w : List ℕ) (a : O) :
    (A).act (arr (transfer L w u)) (routeAt w a) = routeAt w ((A).act (arr u) a) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [transfer_step,Windows.ground,Windows.ground,(A).act_app,ih]

theorem transfer_go (u : CAct) (h : routeAt w a = (γ) i) :
    routeAt w ((A).act (arr u) a) = (γ) (go L (transfer L w u) i) := by
  rw [← transfer_act,h,gamma_go]

theorem saturated_act (u : CAct) (h : Saturated z a) : Saturated z ((A).act (arr u) a) := by
  obtain ⟨w,i,t⟩ := h
  exact ⟨w,_,transfer_go z L u t⟩

theorem saturated_crit (u : CAct) : Saturated z ((A).crit (arr u)) :=
  ⟨[],_,tip_at z L u⟩

#print axioms tip_cut
#print axioms tip_at
#print axioms gamma_go
#print axioms transfer_step
#print axioms transfer_act
#print axioms transfer_go
#print axioms saturated_act
#print axioms saturated_crit

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
