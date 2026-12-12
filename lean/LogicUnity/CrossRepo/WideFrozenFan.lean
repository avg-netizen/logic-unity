import LogicUnity.CrossRepo.WideProducerStage
import LogicUnity.CrossRepo.RawRankFan

/-! An entire frozen reentry is finite at the level of
saved copies: after any reactivated tile callback, the
same word comes back with one fewer saved copy. Erase
the whole frozen/reopened alternation by induction on that
actual copy count, retaining the caller for the original tag. -/
namespace LogicUnity.CrossRepo.WideFrozenFan

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmFan
open LogicUnity.CrossRepo.WideHeaderTileView WideHeaderRoom WideHeaderRequest
open LogicUnity.CrossRepo.WideHeaderTileEntry WideHeaderDryRead
open LogicUnity.CrossRepo.WideFrozenBareResume WideNormalizationTrace
open LogicUnity.CrossRepo.RawRankFan RawLiteralReach RawMacroLeaves RawNumericLeaves

structure CallerFan {k : ℕ} {T : Tile k} (B : HeaderBase T) (P : Pat) where
  fan : Fan P
  calls : ∀ i,Nonempty (Shell B (fan.code i))

def CallerFan.prepend {k n : ℕ} {T : Tile k} {B : HeaderBase T} {P Q : Pat}
    (R : Replay n P Q) (F : CallerFan B Q) : CallerFan B P :=
  ⟨(single R).join (fun _=>F.fan),fun i=>F.calls i.2⟩

def liftShell {k : ℕ} {T : Tile k} {B : HeaderBase T} {F : Room T} {P : Pat}
    (S : Shell (reheadIn_base B F) P) (kept : B.beforeCompanion<+:F.prefixRows) :
    Shell B P :=
  ⟨S.before,S.a,S.c,S.d,S.shape,kept.trans S.keep,S.addr,S.stable,S.order,S.earlier,S.history⟩

def returnedBaseOfRecall {r q t : ℕ} {T : Tile (2*r)} (R : Resumed T q t) :
    HeaderBase (returned (T.atCopy (q+1) t) R.prefixRows R.a R.c R.stable R.addr R.order R.keep R.above) :=
  returned_base (T.atCopy (q+1) t) R.prefixRows R.a R.c R.stable R.addr R.order R.keep R.above R.before

structure RecallCall {r q t : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (R : Resumed T q t) (P : Pat) where
  room : Room T
  route : Replay 1 P ((reheadIn B room).frozen (q+1) t)

theorem recall_call {r q t : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (R : Resumed T q t)
    (J : Callback (returnedBaseOfRecall R) q) : Nonempty (RecallCall B R J.code) := by
  have stable : Stable (returnedBaseOfRecall R).beforeCompanion :=
    WideCompletionWord.stable_even_suffix R.stable (by
      simp [WideWarmExit.firstRow,WideWarmRibbon.X_head,suitable])
  obtain ⟨D⟩ := Callback.shell J stable
  have pre : R.prefixRows<+:D.before := (List.prefix_append ..).trans D.keep
  have kept : T.chart.older<+:D.before :=
    ((T.older_retained (q+1) t).trans R.keep).trans pre
  have at0 : T.frozen (q+1) t<+:D.before := ((List.prefix_append ..).trans R.keep).trans pre
  have above : T.chart.v+2<D.a := D.earlier
  let F : Room T := ⟨D.before,D.a,D.c,D.d,D.stable,D.addr,D.order,D.history,kept,above⟩
  have step := read_in_room B F (q+1) t at0
  have shape : J.code=F.call (q+1) t := D.shape
  exact ⟨⟨F,shape.symm ▸ step⟩⟩

noncomputable def tileFan {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (q : ℕ) : Fan (T.pattern q) where
  I := Callback B q
  code := Callback.code
  reached := Callback.reached
  numeric := tile_entry_numeric T B q

theorem frozen_fan_exists (t : ℕ) : ∀ {r : ℕ} (T : Tile (2*r)) (B : HeaderBase T) (q : ℕ),
    Stable B.beforeCompanion→Nonempty (CallerFan B (T.frozen q t)) := by
  induction t with
  | zero =>
    intro r T B q stable
    have h : Replay 0 (T.frozen q 0) T.stamp.atomPrefix := by
      simpa only [Tile.frozen,Layout.blocks,List.append_nil] using Replay.done T.stamp.atomPrefix
    obtain ⟨S⟩ := Callback.shell (B:=B) (w:=0) PUnit.unit stable
    exact ⟨⟨single h,fun _=>⟨S⟩⟩⟩
  | succ t ih =>
    intro r T B q stable
    cases q with
    | zero =>
      obtain ⟨S⟩ := Callback.shell (B:=B) (w:=0) PUnit.unit stable
      exact ⟨⟨single (zero_frozen T (t+1)),fun _=>⟨S⟩⟩⟩
    | succ q =>
      obtain ⟨R⟩ := resume T q t
      let B' := returnedBaseOfRecall R
      let F := tileFan B' q
      have exits (J : Callback B' q) : Nonempty (CallerFan B J.code) := by
        obtain ⟨W⟩ := recall_call B R J
        let V := reheadIn B W.room
        let base := reheadIn_base B W.room
        obtain ⟨H⟩ := ih V base (q+1) W.room.stable
        have retained : B.beforeCompanion<+:W.room.prefixRows := by
          have p : B.beforeCompanion<+:T.chart.older := by
            rw [T.stamp.shape,B.shape]
            exact (List.prefix_append ..).trans (List.prefix_append ..)
          exact p.trans W.room.keep
        have lifted : CallerFan B (V.frozen (q+1) t) :=
          ⟨H.fan,fun i=>by obtain ⟨S⟩ := H.calls i; exact ⟨liftShell S retained⟩⟩
        exact ⟨lifted.prepend W.route⟩
      let H := fun J : Callback B' q=>Classical.choice (exits J)
      let H' : CallerFan B ((returned (T.atCopy (q+1) t) R.prefixRows R.a R.c R.stable R.addr R.order R.keep R.above).pattern q) :=
        ⟨F.join (fun J=>(H J).fan),fun i=>(H i.1).calls i.2⟩
      exact ⟨H'.prepend R.replay⟩

noncomputable def frozenFan {r : ℕ} (T : Tile (2*r)) (B : HeaderBase T) (q t : ℕ)
    (stable : Stable B.beforeCompanion) : CallerFan B (T.frozen q t) :=
  Classical.choice (frozen_fan_exists t T B q stable)

theorem frozen_rank_iff_original_calls {r : ℕ} (T : Tile (2*r)) (B : HeaderBase T) (q t : ℕ)
    (stable : Stable B.beforeCompanion) {α : Ordinal.{0}} :
    let F := (frozenFan T B q t stable).fan
    HasRankRaw (T.frozen q t) α ↔ (∀ i,Ranked (F.code i)) ∧ α=⨆ i,value (F.code i) :=
  (frozenFan T B q t stable).fan.numeric

end LogicUnity.CrossRepo.WideFrozenFan

#print axioms LogicUnity.CrossRepo.WideFrozenFan.frozen_fan_exists
