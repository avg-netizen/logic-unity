import LogicUnity.CrossRepo.WideHeaderRecall

/-! An older companion can take over the same fixed caller.
The carried first-row history belongs to the caller; it need not
match the companion's older source head. -/
namespace LogicUnity.CrossRepo.WideHeaderRoom

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideHeaderRequest WideHeaderTileView WideHeaderTileReturn
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmSource WideBareWarmReadMap WideBareWarmFan
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideCompletionWord WideNormalizationTrace
open LogicUnity.CrossRepo.WideFirstHistory
open LogicUnity.CrossRepo.WideArchive (Slice)

structure Room {k : ℕ} (T : Tile k) where
  prefixRows : Pat
  a : ℕ
  c : ℕ
  d : ℕ
  stable : Stable prefixRows
  addr : prefixRows.length=c
  order : a<c
  history : FirstHistory prefixRows a c d
  keep : T.chart.older<+:prefixRows
  above : T.chart.v+2<a

def baseRows {k : ℕ} {T : Tile k} (B : HeaderBase T) (R : Room T) : Pat :=
  R.prefixRows++[hook B.s B.t B.readStop R.a R.c]

theorem baseRows_at {k : ℕ} {T : Tile k} (B : HeaderBase T) (R : Room T) :
    (baseRows B R).length+1=R.c+2 := by simp [baseRows,R.addr,Nat.add_assoc]

def chart {k : ℕ} {T : Tile k} (B : HeaderBase T) (R : Room T) : Chart k where
  older := baseRows B R++[atom T.stamp.s T.stamp.t T.stamp.p T.stamp.h R.a R.c]
  u := R.a
  v := R.c
  parent := R.c+2
  owner := R.c+3
  head_order := R.order
  parent_gap := by omega
  owner_gap := by omega
  owner_at := by
    have h := baseRows_at B R
    simp only [List.length_append,List.length_singleton]
    omega
  stable := stable_even_suffix (stable_even_suffix R.stable (by simp [hook,suitable]))
    (by simp [atom,atomAt,suitable])
  predecessor := by
    simpa [atom] using atom_pred (D:=[]) (s:=T.stamp.s) (t:=T.stamp.t) (p:=T.stamp.p) (H:=T.stamp.h)
      (u:=R.a) (v:=R.c) (baseRows_at B R)
  base_in_older := T.chart.base_in_older.trans (R.keep.trans
    ((List.prefix_append ..).trans (List.prefix_append ..)))

def reheadIn {k : ℕ} {T : Tile k} (B : HeaderBase T) (R : Room T) : Tile k where
  chart := chart B R
  stamp := {
    atomPrefix := baseRows B R
    s := T.stamp.s
    t := T.stamp.t
    p := T.stamp.p
    h := T.stamp.h
    d := R.d
    head_older := by
      change T.stamp.t+2<R.a
      have h := T.stamp.head_older
      have uv := T.chart.head_order
      have cover := R.above
      omega
    anchors := by
      refine ⟨T.stamp.anchors.1,?_⟩
      change T.stamp.h<R.a
      have h := T.stamp.anchors.2
      have uv := T.chart.head_order
      have cover := R.above
      omega
    atom_order := T.stamp.atom_order
    firstHistory := R.history.extend ((List.prefix_append ..).trans (List.prefix_append ..))
    addr := baseRows_at B R
    shape := rfl
    base_owner := rfl
  }
  stableBefore := stable_even_suffix R.stable (by simp [hook,suitable])
  baseBefore := T.chart.base_in_older.trans (R.keep.trans (List.prefix_append ..))
  fault := T.fault.extend (by
    apply List.IsPrefix.trans _ (R.keep.trans (List.prefix_append ..))
    rw [T.stamp.shape]
    exact List.prefix_append ..)

def reheadIn_base {k : ℕ} {T : Tile k} (B : HeaderBase T) (R : Room T) :
    HeaderBase (reheadIn B R) where
  beforeCompanion := R.prefixRows
  s := B.s
  t := B.t
  readStop := B.readStop
  head_order := B.head_order
  old_cut := B.old_cut
  head_gap := by
    have lo := B.head_gap
    have hi := T.chart.head_order
    have cover := R.above
    change B.readStop<R.a
    omega
  atV := by change R.prefixRows.length+1=R.c+1; rw [R.addr]
  parent_eq := rfl
  shape := rfl

/-- Band geometry depends only on addresses and atom labels;
the stronger caller history affects no row of the image. -/
theorem image_band {k : ℕ} {T : Tile k} (B : HeaderBase T) (R : Room T) (q : ℕ) :
    (T.band q).map (mapRow (rename T.chart.u T.chart.v R.a R.c))=(reheadIn B R).band q := by
  let f := rename T.chart.u T.chart.v R.a R.c
  have uv := T.chart.head_order
  have pg := B.parent_eq
  have ow := T.stamp.base_owner
  have st1 := T.stamp.atom_order
  have below := T.stamp.head_older
  have ⟨ph,hu⟩ := T.stamp.anchors
  have old (x : ℕ) (hx : x<T.chart.u) : f x=x := if_pos hx
  have own : f T.chart.u=R.a := by simp [f,rename]
  have next : f T.chart.v=R.c := by simp [f,rename,show ¬T.chart.v<T.chart.u by omega,show T.chart.v≠T.chart.u by omega]
  have af (i : ℕ) : f (T.chart.v+1+i)=R.c+1+i := affine uv i
  have next1 : f (T.chart.v+1)=R.c+1 := by simpa only [Nat.add_zero] using af 0
  have parent : f T.chart.parent=R.c+2 := by rw [pg]; exact af 1
  have parent1 : f (T.chart.parent+1)=R.c+3 := by rw [pg]; exact af 2
  have owner (i : ℕ) : f (T.chart.owner+i)=R.c+3+i := by
    have e : T.chart.owner+i=T.chart.v+1+(2+i) := by omega
    rw [e,af]
    omega
  change ([T.atom]++blocks T.chart.u T.chart.v T.chart.parent T.chart.owner k q).map (mapRow f)=_
  rw [List.map_append,List.map_singleton,Tile.atom,
    map_atom (old _ (by omega)) (old _ (by omega)) (old _ (by omega)) (old _ (by omega))
      (old _ hu) own next next1 parent parent1,
    map_blocks own next next1 parent owner]
  rfl

theorem image_layout {k : ℕ} {T : Tile k} (B : HeaderBase T) (R : Room T) (q t : ℕ) :
    let U := reheadIn B R
    ((T.layout q).blocks T.chart.parent t).map (mapRow (rename T.chart.u T.chart.v R.a R.c))=
      (U.layout q).blocks U.chart.parent t := by
  let U := reheadIn B R
  let f := rename T.chart.u T.chart.v R.a R.c
  change ((T.layout q).blocks T.chart.parent t).map (mapRow f)=(U.layout q).blocks U.chart.parent t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Layout.blocks,Layout.blocks,List.map_append,ih]
    congr 1
    change (((T.band q).map (mapRow (sh T.chart.parent
      (T.chart.parent+(T.layout q).width*t-T.chart.parent)))).map (mapRow f))=
      (U.band q).map (mapRow (sh U.chart.parent
        (U.chart.parent+(U.layout q).width*t-U.chart.parent)))
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,T.layout_width,U.layout_width,
      ←image_band B R,List.map_map,List.map_map]
    apply List.map_congr_left
    intro r hr
    exact hook_shift_commute B R.a R.c _ R.order R.above hr

def Room.call {k : ℕ} {T : Tile k} (R : Room T) (q t : ℕ) : Pat :=
  R.prefixRows++[hook T.chart.u T.chart.v (T.atCopy q t).chart.parent R.a R.c]

theorem read_in_room {k : ℕ} {T : Tile k} (B : HeaderBase T) (R : Room T) (q t : ℕ)
    (frozen : T.frozen q t<+:R.prefixRows) :
    Replay 1 (R.call q t) ((reheadIn B R).frozen q t) := by
  let U := reheadIn B R
  let Q := R.prefixRows
  let S := headerSlice B q t
  let p := (T.atCopy q t).chart.parent
  let f := rename T.chart.u T.chart.v R.a R.c
  have pre : 2≤Q.length := (T.chart.base_in_older.trans R.keep).length_le
  have size : Q.length≠1 := by omega
  have old : S.Present Q := (headerSlice_present B q t).extend frozen
  have hi := headerSlice_stop B q t
  have vp : T.chart.v+1<p := (T.atCopy q t).chart.parent_gap
  have bound : ∀ r∈S.rows,∀ x∈r.1,x≤p ∧ (x<T.chart.u ∨ x=T.chart.u ∨ x=T.chart.v ∨ T.chart.v+1≤x) := by
    intro r hr x hx
    have e := headerSlice_names B q t r hr x hx
    rw [hi] at e
    exact e
  have uv := T.chart.head_order
  have im : Q++S.rows.map (mapRow f)=U.frozen q t := by
    change Q++([hook B.s B.t B.readStop T.chart.u T.chart.v]++
      (T.layout q).blocks T.chart.parent t).map (mapRow f)=_
    rw [List.map_append,List.map_singleton,map_hook B.head_order B.old_cut B.head_gap uv,
      image_layout B R,←List.append_assoc]
    rfl
  have cp := hook_copy Q S T.chart.u T.chart.v p R.a R.c uv vp rfl hi old size bound
  rw [im] at cp
  have mv := M_of_triv cp (by
    intro r hr fit
    simpa only [List.append_nil,Tile.frozen] using U.stableCopies q t [] r hr fit)
  exact .transient (case_of_copy size cp (by simp [hook]) (by simp [hook])) mv (.done _)

end LogicUnity.CrossRepo.WideHeaderRoom

#print axioms LogicUnity.CrossRepo.WideHeaderRoom.read_in_room
