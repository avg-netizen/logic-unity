import LogicUnity.CrossRepo.WideLateProducerRoom
import LogicUnity.CrossRepo.WideFrozenBareResume

/-! The dry callback reaches the exact old frozen producer
in either kind of body creation. This unifies the early
and late warm exits at the original header interpreter. -/
namespace LogicUnity.CrossRepo.WideProducerStage

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmFan WideBareWarmTileReturn
open LogicUnity.CrossRepo.WideHeaderTileView WideHeaderRoom WideHeaderRequest
open LogicUnity.CrossRepo.WideLateProducerRoom WideLateTileReturn
open LogicUnity.CrossRepo.WideHeaderTileEntry WideHeaderDryRead
open LogicUnity.CrossRepo.WideFrozenBareResume WideNormalizationTrace
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawLiteralReach

inductive Stage (r : ℕ) where
  | initial (T : Tile (2*r)) (B : HeaderBase T)
  | archive (T : Tile (2*r)) (B : HeaderBase T) (q t : ℕ)

def Stage.original {r : ℕ} : Stage r→Tile (2*r)
  | .initial T _ => T
  | .archive T _ _ _ => T

def Stage.base {r : ℕ} : (G : Stage r)→HeaderBase G.original
  | .initial _ B => B
  | .archive _ B _ _ => B

def Stage.q {r : ℕ} : Stage r→ℕ
  | .initial .. => 0
  | .archive _ _ q _ => q

def Stage.t {r : ℕ} : Stage r→ℕ
  | .initial .. => 0
  | .archive _ _ _ t => t

def Stage.tile {r : ℕ} : Stage r→Tile (2*r)
  | .initial T _ => T
  | .archive T _ q t => T.atCopy q t

theorem Stage.older {r : ℕ} (G : Stage r) : G.original.chart.older<+:G.tile.chart.older := by
  cases G with
  | initial T B => exact List.prefix_rfl
  | archive T B q t => exact T.older_retained q t

theorem Stage.u_eq {r : ℕ} (G : Stage r) : G.tile.chart.u=G.original.chart.u := by cases G <;> rfl

theorem Stage.v_eq {r : ℕ} (G : Stage r) : G.tile.chart.v=G.original.chart.v := by cases G <;> rfl

theorem Stage.parent_eq {r : ℕ} (G : Stage r) :
    G.tile.chart.parent=(G.original.atCopy G.q G.t).chart.parent := by
  cases G with
  | initial T B => simp [Stage.tile,Stage.original,Stage.q,Stage.t,Tile.atCopy,Tile.chartAt,Tile.offset]
  | archive T B q t => rfl

theorem Stage.frozen_in {r : ℕ} (G : Stage r) : G.original.frozen G.q G.t<+:G.tile.chart.older := by
  cases G with
  | initial T B =>
    change T.frozen 0 0<+:T.chart.older
    rw [T.stamp.shape]
    simpa only [Tile.frozen,Layout.blocks,List.append_nil] using
      (List.prefix_append T.stamp.atomPrefix [_])
  | archive T B q t => exact List.prefix_append ..

structure Reopened {r : ℕ} (G : Stage r) (P : Pat) where
  room : Room G.original
  run : Replay 2 P ((reheadIn G.base room).frozen G.q G.t)

theorem dry_callback_reopens_keeps {r w : ℕ} (G : Stage r) (R : ProducerRoom G.tile)
    (J : Callback (returnedBase R.room) w) :
    ∃ W : Reopened G J.code,R.room.before<+:W.room.prefixRows := by
  obtain ⟨S,pop⟩ := callbacks_return R w J
  have has : R.room.before<+:S.before := (List.prefix_append ..).trans S.keep
  have older : G.tile.chart.older<+:S.before := R.room.older.trans has
  have big : G.original.chart.v+2<S.a := by
    have p := G.tile.chart.parent_gap
    have low := R.olderCut
    have st := R.room.order
    have up := S.earlier
    change R.room.t+2<S.a at up
    rw [G.v_eq] at p
    omega
  let F : Room G.original :=
    ⟨S.before,S.a,S.c,S.d,S.stable,S.addr,S.order,S.history,G.older.trans older,big⟩
  have returned := read_in_room G.base F G.q G.t (G.frozen_in.trans older)
  have matchCall : F.call G.q G.t=S.before++[hook G.tile.chart.u G.tile.chart.v G.tile.chart.parent S.a S.c] := by
    unfold Room.call
    rw [←G.u_eq,←G.v_eq,←G.parent_eq]
  rw [matchCall] at returned
  exact ⟨⟨F,pop.append returned⟩,has⟩

theorem dry_callback_reopens {r w : ℕ} (G : Stage r) (R : ProducerRoom G.tile)
    (J : Callback (returnedBase R.room) w) : Nonempty (Reopened G J.code) := by
  obtain ⟨W,_⟩ := dry_callback_reopens_keeps G R J
  exact ⟨W⟩

inductive AfterFrozen {r : ℕ} (G : Stage r) {P : Pat} (R : Reopened G P) : Pat→Prop
  | companion : G.q=0 ∨ G.t=0 → AfterFrozen G R (reheadIn G.base R.room).stamp.atomPrefix
  | resumed {q t : ℕ} (Q : Resumed (reheadIn G.base R.room) q t)
      (a : G.q=q+1) (b : G.t=t+1) :
      AfterFrozen G R ((returned ((reheadIn G.base R.room).atCopy (q+1) t)
        Q.prefixRows Q.a Q.c Q.stable Q.addr Q.order Q.keep Q.above).pattern q)

theorem AfterFrozen.replay {r : ℕ} {G : Stage r} {P Q : Pat} {R : Reopened G P}
    (result : AfterFrozen G R Q) : ∃ n,Replay n P Q := by
  cases result with
  | companion h =>
    rcases h with zero|zero
    · have run := R.run
      rw [zero] at run
      exact ⟨_,run.append (zero_frozen (reheadIn G.base R.room) G.t)⟩
    · have run := R.run
      rw [zero] at run
      exact ⟨2,by simpa only [Tile.frozen,Layout.blocks,List.append_nil] using run⟩
  | resumed Q q t =>
    have run := R.run
    rw [q,t] at run
    exact ⟨_,run.append Q.replay⟩

theorem after_frozen_exists {r : ℕ} (G : Stage r) {P : Pat} (R : Reopened G P) :
    ∃ Q,AfterFrozen G R Q := by
  cases hq : G.q with
  | zero => exact ⟨_,.companion (Or.inl hq)⟩
  | succ q =>
    cases ht : G.t with
    | zero => exact ⟨_,.companion (Or.inr ht)⟩
    | succ t =>
      obtain ⟨T⟩ := resume (reheadIn G.base R.room) q t
      exact ⟨_,.resumed T hq ht⟩

theorem callback_through_old_source {r w : ℕ} (G : Stage r) (R : ProducerRoom G.tile)
    (J : Callback (returnedBase R.room) w) :
    ∃ (Q : Pat) (K : Reopened G J.code),AfterFrozen G K Q := by
  obtain ⟨K⟩ := dry_callback_reopens G R J
  obtain ⟨Q,path⟩ := after_frozen_exists G K
  exact ⟨Q,K,path⟩

noncomputable def callbackCode {r w : ℕ} (G : Stage r) (R : ProducerRoom G.tile)
    (J : Callback (returnedBase R.room) w) : Pat := Classical.choose (callback_through_old_source G R J)

theorem callback_replay {r w : ℕ} (G : Stage r) (R : ProducerRoom G.tile)
    (J : Callback (returnedBase R.room) w) : ∃ n,Replay n J.code (callbackCode G R J) := by
  obtain ⟨K,path⟩ := Classical.choose_spec (callback_through_old_source G R J)
  exact path.replay

theorem reentered_numeric {r : ℕ} (G : Stage r) (R : ProducerRoom G.tile) (w : ℕ)
    {α : Ordinal.{0}} : HasRankRaw ((returnedTile R.room).pattern w) α ↔
      (∀ J : Callback (returnedBase R.room) w,Ranked (callbackCode G R J)) ∧
        α=⨆ J : Callback (returnedBase R.room) w,value (callbackCode G R J) := by
  rw [tile_entry_numeric _ (returnedBase R.room)]
  have h {β : Ordinal.{0}} (J : Callback (returnedBase R.room) w) :
      HasRankRaw J.code β ↔ HasRankRaw (callbackCode G R J) β := by
    obtain ⟨_,path⟩ := callback_replay G R J
    exact path.rank_iff
  have moves (J : Callback (returnedBase R.room) w) : Ranked J.code ↔ Ranked (callbackCode G R J) :=
    ⟨fun ⟨_,g⟩=>⟨_,(h J).mp g⟩,fun ⟨_,g⟩=>⟨_,(h J).mpr g⟩⟩
  have sup (all : ∀ J : Callback (returnedBase R.room) w,Ranked J.code) :
      (⨆ J : Callback (returnedBase R.room) w,value J.code)=⨆ J : Callback (returnedBase R.room) w,
        value (callbackCode G R J) :=
    congrArg (fun f : Callback (returnedBase R.room) w→Ordinal.{0}=>⨆ J,f J) (funext
      fun J=>(value_eq ((h J).mp (value_rank (all J)))).symm)
  exact ⟨fun ⟨p,e⟩=>⟨fun J=>(moves J).mp (p J),e.trans (sup p)⟩,
    fun ⟨p,e⟩=>⟨fun J=>(moves J).mpr (p J),e.trans (sup (fun J=>(moves J).mpr (p J))).symm⟩⟩

end LogicUnity.CrossRepo.WideProducerStage

#print axioms LogicUnity.CrossRepo.WideProducerStage.reentered_numeric
