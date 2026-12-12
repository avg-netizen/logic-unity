import LogicUnity.CrossRepo.WideSeedCompanions

/-! An older companion may read tiles with more than one
warm block. Its final earlier tile is opened without a
new expansion. The recall consumes one archived tile and
leaves an active word with one fewer block than that tile. -/
namespace LogicUnity.CrossRepo.WideHeaderRecall

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmRead
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmSource WideWarmSweep WideNormalizationTrace
open LogicUnity.CrossRepo.WideHeaderTileView WideHeaderTileReturn WideHeaderRequest

structure Recall (r q t : ℕ) where
  tile : Tile (2*r)
  base : HeaderBase tile
  prefixRows : Pat
  a : ℕ
  c : ℕ
  stable : Stable prefixRows
  addr : prefixRows.length+1=c
  increasing : a<c
  older : tile.chart.older<+:prefixRows
  high : tile.chart.v+2<a
  frozen : tile.frozen (q+1) t<+:prefixRows

def Recall.pattern {r q t : ℕ} (X : Recall r q t) : Pat :=
  newPrefix (X.tile.atCopy (q+1) t).chart X.prefixRows X.a X.c

def Recall.reheaded {r q t : ℕ} (X : Recall r q t) : Tile (2*r) :=
  rehead X.base X.prefixRows X.a X.c X.stable X.addr X.increasing X.older X.high

def Recall.reheadedBase {r q t : ℕ} (X : Recall r q t) : HeaderBase X.reheaded :=
  rehead_base X.base X.prefixRows X.a X.c X.stable X.addr X.increasing X.older X.high

theorem Recall.copy {r q t : ℕ} (X : Recall r q t) :
    Replay 1 X.pattern (X.reheaded.frozen (q+1) t) :=
  header_read X.base (q+1) t X.prefixRows X.a X.c X.stable X.addr X.increasing X.older X.high X.frozen

def Recall.companion {r q : ℕ} (X : Recall r q 0) : Pat :=
  caller X.tile X.prefixRows X.a X.c++[hook X.base.s X.base.t X.base.readStop X.a X.c]

theorem Recall.finish {r q : ℕ} (X : Recall r q 0) :
    Replay 1 X.pattern X.companion := by
  have replay := X.copy
  simpa [Recall.reheaded,Recall.companion,Tile.frozen,Layout.blocks,rehead,newBase] using replay

structure ReadLanding {r q t : ℕ} (X : Recall r q (t+1)) where
  prefixRows : Pat
  a : ℕ
  c : ℕ
  stable : Stable prefixRows
  addr : prefixRows.length+1=c
  increasing : a<c
  older : (X.reheaded.atCopy (q+1) t).chart.older<+:prefixRows
  high : X.reheaded.chart.v+2<a
  before : (X.reheaded.atCopy (q+1) t).chart.parent<a
  replay : Replay (1+(7*r+1)+((X.reheaded.atCopy (q+1) t).stamp.d+3)) X.pattern
    ((returned (X.reheaded.atCopy (q+1) t) prefixRows a c stable addr increasing older high).pattern q)

def ReadLanding.tile {r q t : ℕ} {X : Recall r q (t+1)} (L : ReadLanding X) : Tile (2*r) :=
  returned (X.reheaded.atCopy (q+1) t) L.prefixRows L.a L.c L.stable L.addr L.increasing L.older L.high

def ReadLanding.base {r q t : ℕ} {X : Recall r q (t+1)} (L : ReadLanding X) : HeaderBase L.tile :=
  returned_base (X.reheaded.atCopy (q+1) t) L.prefixRows L.a L.c L.stable L.addr L.increasing
    L.older L.high L.before

def ReadLanding.recall {r q t : ℕ} {X : Recall r q (t+1)} (L : ReadLanding X) : Recall r q t where
  tile := X.reheaded
  base := X.reheadedBase
  prefixRows := L.prefixRows
  a := L.a
  c := L.c
  stable := L.stable
  addr := L.addr
  increasing := L.increasing
  older := (X.reheaded.older_retained (q+1) t).trans L.older
  high := L.high
  frozen := (List.prefix_append ..).trans L.older

theorem ReadLanding.prefix_eq {r q t : ℕ} {X : Recall r q (t+1)} (L : ReadLanding X) :
    L.tile.stamp.atomPrefix=L.recall.pattern := rfl

theorem recall_last {k : ℕ} (T : Tile k) (q t : ℕ) :
    let U := T.atCopy (q+1) t
    let C := U.chart.copy q
    T.frozen (q+1) (t+1)=C.older++C.window := by
  let U := T.atCopy (q+1) t
  unfold Tile.frozen
  rw [T.copy_snoc,U.band_shape,←layout_blocks U.chart,U.chart.copy_snoc]

theorem read_landing_exists {r q t : ℕ} (X : Recall r q (t+1)) : Nonempty (ReadLanding X) := by
  let U := X.reheaded
  let V := U.atCopy (q+1) t
  let C := V.chart.copy q
  have first := X.copy
  rw [recall_last] at first
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,sweep⟩ := C.sweep
  have old := retained_older V.chart q keep
  have top : C.owner+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  have vp : V.chart.parent<C.owner := C.owner_gap
  have par : U.chart.v+1<V.chart.parent := V.chart.parent_gap
  have high : U.chart.v+2<a := by omega
  have before : V.chart.parent<a := by omega
  obtain ⟨last,_⟩ := return_limit V.stamp q e P a c early late st len ac keep
  refine ⟨⟨P,a,c,st,len,ac,old,high,before,?_⟩⟩
  rw [returned_pattern]
  exact (first.append sweep).append last

noncomputable def readLanding {r q t : ℕ} (X : Recall r q (t+1)) : ReadLanding X :=
  Classical.choice (read_landing_exists X)

theorem recall_rank_iff {r q t : ℕ} (X : Recall r q (t+1)) {α : Ordinal.{0}} :
    HasRankRaw X.pattern α ↔ HasRankRaw ((readLanding X).tile.pattern q) α :=
  (readLanding X).replay.rank_iff

end LogicUnity.CrossRepo.WideHeaderRecall

#print axioms LogicUnity.CrossRepo.WideHeaderRecall.ReadLanding.prefix_eq
#print axioms LogicUnity.CrossRepo.WideHeaderRecall.recall_rank_iff
