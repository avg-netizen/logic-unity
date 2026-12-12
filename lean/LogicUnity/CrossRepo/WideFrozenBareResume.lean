import LogicUnity.CrossRepo.WideHeadHeaderRead
import LogicUnity.CrossRepo.WideWarmSweepSource

/-! A frozen header reached by a bare-body read has the
same exact continuation as a frozen header read by a
ordinary ticket. No numerical rank is assumed. -/
namespace LogicUnity.CrossRepo.WideFrozenBareResume

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmFan WideBareWarmTileReturn WideBareWarmRead
open LogicUnity.CrossRepo.WideBareWarmSource WideBareWarmAtom
open LogicUnity.CrossRepo.WideHeaderRecall WideWarmSweep WideWarmSweepSource
open LogicUnity.CrossRepo.WideNormalizationTrace

theorem zero_frozen {k : ℕ} (T : Tile k) (n : ℕ) :
    Replay n (T.frozen 0 n) T.stamp.atomPrefix := by
  have st := T.stamp.atom_order
  have a := T.stamp.anchors
  have b := T.chart.head_order
  have c := T.chart.parent_gap
  have width0 : (T.layout 0).width=1 := by rw [T.layout_width]; simp [width]
  have e : (T.layout 0).blocks T.chart.parent n=
      replicas T.stamp.s T.stamp.t T.stamp.p T.stamp.h T.chart.u T.chart.v T.chart.parent n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Layout.blocks,replicas,ih]
      congr 1
      change (T.band 0).map (mapRow (sh T.chart.parent (T.chart.parent+(T.layout 0).width*n-T.chart.parent)))=_
      rw [Nat.add_sub_cancel_left,width0,Nat.one_mul]
      change [T.atom].map (mapRow (sh T.chart.parent n))=_
      rw [List.map_singleton,T.atom_shift]
  unfold Tile.frozen
  rw [e]
  exact replicas_return T.fault a.1.le a.2 b c T.baseBefore.length_le n

structure Resumed {r : ℕ} (T : Tile (2*r)) (q t : ℕ) where
  prefixRows : Pat
  a : ℕ
  c : ℕ
  stable : Stable prefixRows
  addr : prefixRows.length+1=c
  above : (T.atCopy (q+1) t).chart.v+2<a
  before : (T.atCopy (q+1) t).chart.parent<a
  order : a<c
  keep : (T.atCopy (q+1) t).chart.older<+:prefixRows
  source : BodySource prefixRows a
  replay : Replay (7*r+1+(T.stamp.d+3)) (T.frozen (q+1) (t+1))
    ((returned (T.atCopy (q+1) t) prefixRows a c stable addr order keep above).pattern q)

theorem resume {r : ℕ} (T : Tile (2*r)) (q t : ℕ) : Nonempty (Resumed T q t) := by
  let V := T.atCopy (q+1) t
  let C := V.chart.copy q
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,run,source⟩ := sweep_source C
  have top : C.owner+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  have above := C.owner_gap
  have pg := C.parent_gap
  have b : V.chart.parent<a := by change C.parent<a; omega
  have hi : V.chart.v+2<a := by change C.v+2<a; omega
  have old := retained_older V.chart q keep
  obtain ⟨fin,lim⟩ := return_limit V.stamp q e P a c early late st len ac keep
  have path := run.append fin
  have eq : T.frozen (q+1) (t+1)=C.older++C.window := recall_last T q t
  rw [←eq,←returned_pattern V P q a c st len ac old hi] at path
  exact ⟨⟨P,a,c,st,len,hi,b,ac,old,source,path⟩⟩

end LogicUnity.CrossRepo.WideFrozenBareResume
