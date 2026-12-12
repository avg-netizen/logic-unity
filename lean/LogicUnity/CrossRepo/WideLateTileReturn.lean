import LogicUnity.CrossRepo.WideLateChartReentry
import LogicUnity.CrossRepo.WideHeaderTileView

/-! The last first-row request of the copied late band
peels its actual first history to a typed tile limit. Its
older atom fault and its entire active word are retained. -/
namespace LogicUnity.CrossRepo.WideLateTileReturn

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmTile WideBareWarmSource WideBareWarmReadMap
open LogicUnity.CrossRepo.WideHeaderTileView WideFirstHistory WideWarmExit WideWarmRibbon
open LogicUnity.CrossRepo.WideHeaderRequest (hook)
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideNormalizationTrace

structure FreshRoom {k : ℕ} (T : Tile k) where
  before : Pat
  s : ℕ
  t : ℕ
  a : ℕ
  c : ℕ
  addr : before.length+1=c
  older : T.chart.older<+:before
  history : FirstHistory before s t (T.stamp.d+1)
  order : s<t
  below : t+2<a
  earliest : T.chart.u<a
  ac : a<c
  stable : Stable before

def pair {k : ℕ} {T : Tile k} (R : FreshRoom T) : Pat :=
  [firstRow R.s R.t R.a R.c,hook R.s R.t (R.t+2) R.a R.c]

def rest {k : ℕ} {T : Tile k} (R : FreshRoom T) : Pat := R.before++pair R

theorem rest_start {k : ℕ} {T : Tile k} (R : FreshRoom T) : (rest R).length+1=R.c+2 := by
  have q := R.addr
  simp [rest,pair]
  omega

theorem rest_stable {k : ℕ} {T : Tile k} (R : FreshRoom T) : Stable (rest R) :=
  stable_even_suffix R.stable (by simp [pair,firstRow,X_head,hook,suitable])

def returnedChart {k : ℕ} {T : Tile k} (R : FreshRoom T) : Chart k where
  older := rest R++[atom T.stamp.s T.stamp.t T.stamp.p T.stamp.h R.a R.c]
  u := R.a
  v := R.c
  parent := R.c+2
  owner := R.c+3
  head_order := R.ac
  parent_gap := by omega
  owner_gap := by omega
  owner_at := by have n := rest_start R; simp; omega
  stable := stable_even_suffix (rest_stable R) (by simp [atom,atomAt,suitable])
  predecessor := by
    simpa only [atom,List.append_nil] using (atom_pred (D:=[]) (s:=T.stamp.s)
      (t:=T.stamp.t) (p:=T.stamp.p) (H:=T.stamp.h) (u:=R.a) (v:=R.c) (rest_start R))
  base_in_older := (T.chart.base_in_older.trans R.older).trans
    ((List.prefix_append ..).trans (List.prefix_append ..))

theorem returned_history {k : ℕ} {T : Tile k} (R : FreshRoom T) :
    FirstHistory (rest R) R.a R.c (T.stamp.d+2) := by
  have first : (⟨R.c,[firstRow R.s R.t R.a R.c]⟩ : Slice).Present (rest R) :=
    ⟨R.before,[hook R.s R.t (R.t+2) R.a R.c],R.addr,by simp [rest,pair,List.append_assoc]⟩
  exact .shifted (R.history.extend (List.prefix_append ..)) R.below R.ac first

def returnedTile {k : ℕ} {T : Tile k} (R : FreshRoom T) : Tile k where
  chart := returnedChart R
  stamp := {
    atomPrefix := rest R
    s := T.stamp.s
    t := T.stamp.t
    p := T.stamp.p
    h := T.stamp.h
    d := T.stamp.d+2
    head_older := T.stamp.head_older.trans R.earliest
    anchors := ⟨T.stamp.anchors.1,T.stamp.anchors.2.trans R.earliest⟩
    atom_order := T.stamp.atom_order
    firstHistory := (returned_history R).extend (List.prefix_append ..)
    addr := rest_start R
    shape := rfl
    base_owner := by simp [returnedChart,Nat.add_assoc]
  }
  stableBefore := rest_stable R
  baseBefore := T.chart.base_in_older.trans (R.older.trans (List.prefix_append ..))
  fault := T.fault.extend (by
    have q : T.stamp.atomPrefix<+:T.chart.older := by rw [T.stamp.shape]; exact List.prefix_append ..
    exact q.trans (R.older.trans (List.prefix_append ..)))

def returnedBase {k : ℕ} {T : Tile k} (R : FreshRoom T) : HeaderBase (returnedTile R) where
  beforeCompanion := R.before++[firstRow R.s R.t R.a R.c]
  s := R.s
  t := R.t
  readStop := R.t+2
  head_order := R.order
  old_cut := by omega
  head_gap := R.below
  atV := by change (R.before++[_]).length+1=R.c+1; simp [R.addr]
  parent_eq := rfl
  shape := by simp [returnedTile,returnedChart,rest,pair,List.append_assoc]

theorem peel_returned {k : ℕ} {T : Tile k} (R : FreshRoom T) (w : ℕ)
    (stable : Stable (rest R++result T.stamp w R.a R.c)) :
    Replay (T.stamp.d+3)
      ((rest R++result T.stamp w R.a R.c)++[firstRow R.a R.c (R.c+2) (destination R.c k w)])
      ((returnedTile R).pattern w) := by
  let P := rest R++result T.stamp w R.a R.c
  have old := (returned_history R).extend (List.prefix_append (rest R) (result T.stamp w R.a R.c))
  have sz : P.length≠1 := by
    have pre : base<+:P := (T.chart.base_in_older.trans R.older).trans
      ((List.prefix_append ..).trans (List.prefix_append ..))
    have two := pre.length_le
    change 2≤P.length at two
    omega
  have mv := old.first_return (R.c+2) (destination R.c k w) (by omega) sz stable
  have endEq : (returnedTile R).pattern w=P++[nodeRow (R.c+2) (destination R.c k w)] := by
    have endAt : R.c+2+(1+(3*k+5)*w)=R.c+3+(3*k+5)*w := by omega
    simp [Tile.pattern,Tile.band,Tile.atom,returnedTile,returnedChart,P,result,destination,width,
      atom,List.append_assoc,endAt]
  rw [endEq]
  exact mv

end LogicUnity.CrossRepo.WideLateTileReturn
