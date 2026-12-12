import LogicUnity.CrossRepo.WideEarlyBodyOrigin
import LogicUnity.CrossRepo.WideWarmSourceCopies
import LogicUnity.CrossRepo.WideFrozenBareResume

/-! The zero-word endpoint of an actual return invokes
its precise earlier frozen header, even after any
permitted warm-body copy. This is an unpaid raw move. -/
namespace LogicUnity.CrossRepo.WideEarlyBareRead

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideEarlyBodyOrigin WideWarmSourceCopies
open LogicUnity.CrossRepo.WideOuterHeadBody
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmFan WideHeaderTileView WideHeaderRoom
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideEmptySpine WideHeadEven
open LogicUnity.CrossRepo.WideHeadHeaderRead WideFrozenBareResume WideNormalizationTrace
open LogicUnity.CrossRepo.RawLiteralReach RawMacroLeaves

structure FrozenRead (P : Pat) where
  tile : Tile 0
  base : HeaderBase tile
  q : ℕ
  t : ℕ
  room : Room tile
  replay : Replay 1 P ((reheadIn base room).frozen q t)

theorem copied_early_reader_exact {h d : ℕ} {B D : Body h d} {T : Tile 0}
    (baseT : HeaderBase T) (C : Chart 0) (q t : ℕ)
    (u : C.u=T.chart.u) (v : C.v=T.chart.v) (p : C.parent=(T.atCopy q t).chart.parent)
    (older : T.chart.older<+:C.older) (frozen : T.frozen q t<+:C.older)
    (src : B.prefix=C.site.cut) (a : B.H.a=C.site.start) (move : B.reads D) :
    ∃ R : Room T,Replay 1 D.prefix ((reheadIn baseT R).frozen q t) := by
  obtain ⟨S,shape,hu,hv,hp,nil,retained⟩ := early_copied C.site src a move
  change S.u=C.u at hu
  change S.v=C.v at hv
  change S.parent=C.parent at hp
  change S.spine=[] at nil
  have keepC : C.older<+:C.site.preRows := List.prefix_append ..
  let P := S.preRows++ribbonHead [S.u,S.v,S.v+1] [] S.parent S.start
  have keep : C.older<+:P := (keepC.trans retained).trans (List.prefix_append ..)
  have gap : S.parent<S.start := S.parent_before.trans S.seam_before
  have address : P.length+1=S.start+2 := by
    have x := S.start_at
    simp only [P,List.length_append,ribbonHead_length,List.length_nil]
    omega
  have pred := S.pred
  rw [nil] at pred
  change completionPredecessor S.preRows S.parent=S.v+1 at pred
  have st : Stable P := empty_ribbon_stable S.preRows S.u S.v S.parent S.start S.stable S.start_at gap pred
  have sa : T.chart.v+2<S.start := by
    have h := S.parent_large
    rw [hv,v] at h
    omega
  obtain ⟨R,aR,cR,run⟩ := head_reads_header baseT q t P address sa (by omega)
    (older.trans keep) st (frozen.trans keep)
  have exactCut : D.prefix=P++[X_head T.chart.u T.chart.v (T.atCopy q t).chart.parent S.start (S.start+2)] := by
    rw [shape]
    simp only [HeadSite.cut,cutY,readY,nil,List.length_nil,Nat.mul_zero,Nat.add_zero,tape_head,List.append_nil,P,
      hu,hv,hp,u,v,p]
  exact ⟨R,exactCut.symm ▸ run⟩

theorem copied_early_reader {h d : ℕ} {B D : Body h d} {T : Tile 0}
    (baseT : HeaderBase T) (C : Chart 0) (q t : ℕ)
    (u : C.u=T.chart.u) (v : C.v=T.chart.v) (p : C.parent=(T.atCopy q t).chart.parent)
    (older : T.chart.older<+:C.older) (frozen : T.frozen q t<+:C.older)
    (src : B.prefix=C.site.cut) (a : B.H.a=C.site.start) (move : B.reads D) :
    Nonempty (FrozenRead D.prefix) := by
  obtain ⟨R,run⟩ := copied_early_reader_exact baseT C q t u v p older frozen src a move
  exact ⟨⟨T,baseT,q,t,R,run⟩⟩

theorem early_reader {h d : ℕ} {B D : Body h d}
    (src : EarlySource B.prefix B.H.a) (move : B.reads D) : Nonempty (FrozenRead D.prefix) := by
  cases src with
  | initial T B0 n eq a =>
    let C := T.chart.copy n
    have keep : T.chart.older<+:C.older := List.prefix_append ..
    have frozen : T.frozen 0 0<+:C.older := by
      have p : T.stamp.atomPrefix<+:T.chart.older := by rw [T.stamp.shape]; exact List.prefix_append ..
      simpa only [Tile.frozen,Layout.blocks,List.append_nil] using p.trans keep
    exact copied_early_reader B0 C 0 0 rfl rfl (by simp [C,Chart.copy,Tile.atCopy,Tile.chartAt,Tile.offset])
      keep frozen eq a move
  | archived T B0 q t n eq a =>
    let V := T.atCopy q t
    let C := V.chart.copy n
    have live : V.chart.older<+:C.older := List.prefix_append ..
    have kept : T.chart.older<+:C.older := (T.older_retained q t).trans live
    have frozen : T.frozen q t<+:C.older := (List.prefix_append ..).trans live
    exact copied_early_reader B0 C q t rfl rfl rfl kept frozen eq a move

theorem early_reads_rest {P : Pat} (F : FrozenRead P) :
    (∃ n,Replay n P (reheadIn F.base F.room).stamp.atomPrefix) ∨
      ∃ q t,∃ R : Resumed (r:=0) (reheadIn F.base F.room) q t,
        ∃ n,Replay n P ((returned ((reheadIn F.base F.room).atCopy (q+1) t)
          R.prefixRows R.a R.c R.stable R.addr R.order R.keep R.above).pattern q) := by
  let U := reheadIn F.base F.room
  cases eq : F.q with
  | zero =>
    left
    have r := F.replay
    change Replay 1 P (U.frozen F.q F.t) at r
    rw [eq] at r
    exact ⟨_,r.append (zero_frozen U F.t)⟩
  | succ q =>
    cases et : F.t with
    | zero =>
      left
      have r := F.replay
      change Replay 1 P (U.frozen F.q F.t) at r
      rw [et] at r
      exact ⟨1,by simpa only [Tile.frozen,Layout.blocks,List.append_nil] using r⟩
    | succ t =>
      right
      obtain ⟨R⟩ := resume (r:=0) U q t
      have r := F.replay
      change Replay 1 P (U.frozen F.q F.t) at r
      rw [eq,et] at r
      exact ⟨q,t,R,_,r.append R.replay⟩

end LogicUnity.CrossRepo.WideEarlyBareRead
