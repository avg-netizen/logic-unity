import LogicUnity.CrossRepo.WideLateTileReturn
import LogicUnity.CrossRepo.WideHeaderDryRead

/-! The returned tile's companion is a dry intermediate
header. Its first history and the older live hook are both
read from concrete rows in the original producer. -/
namespace LogicUnity.CrossRepo.WideLateProducerRoom

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmTile WideBareWarmSource
open LogicUnity.CrossRepo.WideWarmRun WideWarmSweep WideWarmEven WideWarmPair WideWarmRibbon
open LogicUnity.CrossRepo.WideWarmArchive (archive_append)
open LogicUnity.CrossRepo.WideLateProducerRead WideLateTileReturn
open LogicUnity.CrossRepo.WideHeaderRequest (hook)
open LogicUnity.CrossRepo.WideHeaderTileEntry WideHeaderDryRead WideHeaderTileView
open LogicUnity.CrossRepo.WideFirstHistory WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

theorem producer_first_shape {r : ℕ} (T : Tile (2*(r+1))) (w a c : ℕ) :
    let S := (T.chart.copy w).site.next
    evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a c 0=
      firstRow T.chart.u T.chart.v a c := by
  rfl

theorem producer_hook_shape {r : ℕ} (T : Tile (2*(r+1))) (w a c : ℕ) :
    let S := (T.chart.copy w).site.next
    evenHead [S.u,S.v,S.v+1] (selectedSpine S false) a c 1=
      hook T.chart.u T.chart.v T.chart.parent a c := by
  rfl

structure ProducerRoom {k : ℕ} (T : Tile k) where
  room : FreshRoom T
  olderCut : T.chart.parent<room.s
  hookAt : (⟨room.t+1,[hook T.chart.u T.chart.v T.chart.parent room.s room.t]⟩ : Slice).Present room.before

def ofProducer {F : Pat} {r : ℕ} (T : Tile (2*(r+1))) (w : ℕ)
    (parity : Bool) (J : Frame F) (anchor : AnchorOK (T.chart.copy w).site.next parity J.anchor)
    (K : Pat) (a c : ℕ) (len : K.length+1=c) (st : Stable K) (ac : a<c)
    (hi : J.start+2<a)
    (old : (T.chart.copy w).site.next.preRows<+:J.preRows)
    (mem : currentRows (T.chart.copy w).site.next J.preRows J.anchor J.start<+:K) :
    ProducerRoom T := by
  let Root := (T.chart.copy w).site
  let S := Root.next
  have rp : Root.preRows<+:S.preRows := by
    rw [show S.preRows=Root.preRows++(WideWarmArchive.oddSlice Root).rows++
      (WideWarmArchive.evenSlice Root).rows from archive_append Root]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  have oldChart : T.chart.older<+:Root.preRows := (List.prefix_append ..).trans (List.prefix_append ..)
  have inK : T.chart.older<+:K :=
    oldChart.trans (rp.trans (old.trans ((List.prefix_append ..).trans mem)))
  have first := even_slice J.preRows [S.u,S.v,S.v+1] (selectedSpine S false)
    J.anchor J.start 0 J.start_at (by omega)
  have first' := first.extend mem
  rw [producer_first_shape T w J.anchor J.start,Nat.add_zero] at first'
  have s : T.chart.parent<J.anchor := by
    have p := Root.parent_before.trans Root.seam_before
    have n := Root.parent_before'
    have eq₂ : S.parent=Root.middleSeam := rfl
    have age := S.parent_before.trans S.seam_before
    have dist := S.parent_before'
    have gap := S.next.parent_before.trans S.next.seam_before
    change S.middleSeam<S.next.start at gap
    have j : S.next.start≤J.anchor := by cases parity; exact (anchor.1 rfl).ge; exact (anchor.2 rfl).le
    have eq : Root.parent=T.chart.parent := rfl
    omega
  have root : T.chart.v+2<J.anchor := by have h := T.chart.parent_gap; omega
  have hh : FirstHistory K J.anchor J.start (T.stamp.d+1) :=
    .shifted (T.stamp.firstHistory.extend inK) root J.before first'
  have hk := even_slice J.preRows [S.u,S.v,S.v+1] (selectedSpine S false)
    J.anchor J.start 1 J.start_at (by simp [selectedSpine])
  have stat := hk.extend mem
  rw [producer_hook_shape T w J.anchor J.start] at stat
  have far : T.chart.u<a := by have := J.before; have := T.chart.head_order; have := T.chart.parent_gap; omega
  exact ⟨⟨K,J.anchor,J.start,a,c,len,inK,hh,J.before,hi,far,ac,st⟩,s,stat⟩

theorem callbacks_return {r : ℕ} {T : Tile (2*r)} (A : ProducerRoom T) (w : ℕ)
    (J : Callback (returnedBase A.room) w) :
    ∃ S : Shell (returnedBase A.room) J.code,
      Replay 1 J.code (S.before++[hook T.chart.u T.chart.v T.chart.parent S.a S.c]) := by
  have stable : Stable (returnedBase A.room).beforeCompanion :=
    stable_even_suffix A.room.stable (by simp [firstRow,X_head,suitable])
  obtain ⟨S⟩ := Callback.shell J stable
  have old : (⟨A.room.t+1,[hook T.chart.u T.chart.v T.chart.parent A.room.s A.room.t]⟩ : Slice).Present
      (returnedBase A.room).beforeCompanion := A.hookAt.extend (List.prefix_append ..)
  exact ⟨S,shell_dry_read S rfl T.chart.head_order T.chart.parent_gap A.olderCut old⟩

end LogicUnity.CrossRepo.WideLateProducerRoom
