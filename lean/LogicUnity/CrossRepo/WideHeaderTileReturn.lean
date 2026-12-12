import LogicUnity.CrossRepo.WideHeaderTileView

/-! The header read re-heads its archived tiles, keeping their
faults and the independently recorded first-row history. -/
namespace LogicUnity.CrossRepo.WideHeaderTileReturn

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideHeaderRequest WideHeaderTileView
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmReadMap
open LogicUnity.CrossRepo.WideBareWarmSource WideBareWarmFan WideBareWarmAtom
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideCompletionWord WideNormalizationTrace
open LogicUnity.CrossRepo.WideFirstHistory
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideBareWarmRead (newPrefix)
open LogicUnity.CrossRepo.WideNativeBottomCopy (map_bareWarm)

def caller {k : ℕ} (T : Tile k) (P : Pat) (a c : ℕ) : Pat :=
  P++[firstRow T.chart.u T.chart.v a c]

def newBase {k : ℕ} {T : Tile k} (B : HeaderBase T) (P : Pat) (a c : ℕ) : Pat :=
  caller T P a c++[hook B.s B.t B.readStop a c]

theorem newBase_at {k : ℕ} {T : Tile k} (B : HeaderBase T) {P : Pat} {a c : ℕ}
    (len : P.length+1=c) : (newBase B P a c).length+1=c+2 := by
  simp [newBase,caller,len]

def chart {k : ℕ} {T : Tile k} (B : HeaderBase T) (P : Pat) (a c : ℕ)
    (st : Stable P) (addr : P.length+1=c) (ac : a<c) (keep : T.chart.older<+:P) : Chart k where
  older := newBase B P a c++[atom T.stamp.s T.stamp.t T.stamp.p T.stamp.h a c]
  u := a
  v := c
  parent := c+2
  owner := c+3
  head_order := ac
  parent_gap := by omega
  owner_gap := by omega
  owner_at := by
    have h := newBase_at B (a:=a) addr
    simp only [List.length_append,List.length_singleton]
    omega
  stable := stable_even_suffix
    (stable_even_suffix (stable_even_suffix st (by simp [firstRow,X_head,suitable]))
      (by simp [hook,suitable]))
    (by simp [atom,atomAt,suitable])
  predecessor := by
    simpa [atom] using atom_pred (D:=[]) (s:=T.stamp.s) (t:=T.stamp.t) (p:=T.stamp.p) (H:=T.stamp.h)
      (u:=a) (v:=c) (newBase_at B addr)
  base_in_older := T.chart.base_in_older.trans (keep.trans
    ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))))

def rehead {k : ℕ} {T : Tile k} (B : HeaderBase T) (P : Pat) (a c : ℕ)
    (st : Stable P) (addr : P.length+1=c) (ac : a<c) (keep : T.chart.older<+:P)
    (above : T.chart.v+2<a) : Tile k where
  chart := chart B P a c st addr ac keep
  stamp := {
    atomPrefix := newBase B P a c
    s := T.stamp.s
    t := T.stamp.t
    p := T.stamp.p
    h := T.stamp.h
    d := T.stamp.d+1
    head_older := by
      change T.stamp.t+2<a
      have h := T.stamp.head_older
      have uv := T.chart.head_order
      omega
    anchors := by
      refine ⟨T.stamp.anchors.1,?_⟩
      change T.stamp.h<a
      have h := T.stamp.anchors.2
      have uv := T.chart.head_order
      omega
    atom_order := T.stamp.atom_order
    firstHistory := by
      have q : (caller T P a c)<+:(chart B P a c st addr ac keep).older :=
        (List.prefix_append ..).trans (List.prefix_append ..)
      have pre : T.chart.older<+:(chart B P a c st addr ac keep).older :=
        keep.trans ((List.prefix_append ..).trans q)
      have atHead : (⟨c,[firstRow T.chart.u T.chart.v a c]⟩ : Slice).Present (caller T P a c) :=
        ⟨P,[],addr,by simp [caller]⟩
      exact .shifted (T.stamp.firstHistory.extend pre) above ac (atHead.extend q)
    addr := newBase_at B addr
    shape := rfl
    base_owner := rfl
  }
  stableBefore := stable_even_suffix (stable_even_suffix st (by simp [firstRow,X_head,suitable]))
    (by simp [hook,suitable])
  baseBefore := T.chart.base_in_older.trans (keep.trans
    ((List.prefix_append ..).trans (List.prefix_append ..)))
  fault := T.fault.extend (by
    apply List.IsPrefix.trans _ (keep.trans ((List.prefix_append ..).trans (List.prefix_append ..)))
    rw [T.stamp.shape]
    exact List.prefix_append ..)

def rehead_base {k : ℕ} {T : Tile k} (B : HeaderBase T) (P : Pat) (a c : ℕ)
    (st : Stable P) (addr : P.length+1=c) (ac : a<c) (keep : T.chart.older<+:P)
    (above : T.chart.v+2<a) : HeaderBase (rehead B P a c st addr ac keep above) where
  beforeCompanion := caller T P a c
  s := B.s
  t := B.t
  readStop := B.readStop
  head_order := B.head_order
  old_cut := B.old_cut
  head_gap := by
    have lo := B.head_gap
    have hi := T.chart.head_order
    change B.readStop<a
    omega
  atV := by
    change (caller T P a c).length+1=c+1
    simp [caller,addr]
  parent_eq := rfl
  shape := rfl

theorem hook_band_map {k : ℕ} {T : Tile k} (B : HeaderBase T)
    (P : Pat) (a c : ℕ) (st : Stable P) (addr : P.length+1=c) (ac : a<c)
    (keep : T.chart.older<+:P) (above : T.chart.v+2<a) (q : ℕ) :
    (T.band q).map (mapRow (rename T.chart.u T.chart.v a c))=
      (rehead B P a c st addr ac keep above).band q := by
  let f := rename T.chart.u T.chart.v a c
  have uv := T.chart.head_order
  have pg := B.parent_eq
  have ow := T.stamp.base_owner
  have st1 := T.stamp.atom_order
  have below := T.stamp.head_older
  have ⟨ph,hu⟩ := T.stamp.anchors
  have old (x : ℕ) (hx : x<T.chart.u) : f x=x := if_pos hx
  have own : f T.chart.u=a := by simp [f,rename]
  have next : f T.chart.v=c := by simp [f,rename,show ¬T.chart.v<T.chart.u by omega,show T.chart.v≠T.chart.u by omega]
  have af (i : ℕ) : f (T.chart.v+1+i)=c+1+i := affine uv i
  have next1 : f (T.chart.v+1)=c+1 := by simpa only [Nat.add_zero] using af 0
  have parent : f T.chart.parent=c+2 := by rw [pg]; exact af 1
  have parent1 : f (T.chart.parent+1)=c+3 := by rw [pg]; exact af 2
  have owner (i : ℕ) : f (T.chart.owner+i)=c+3+i := by
    have e : T.chart.owner+i=T.chart.v+1+(2+i) := by omega
    rw [e,af]
    omega
  change ([T.atom]++blocks T.chart.u T.chart.v T.chart.parent T.chart.owner k q).map (mapRow f)=_
  rw [List.map_append,List.map_singleton,Tile.atom,
    map_atom (old _ (by omega)) (old _ (by omega)) (old _ (by omega)) (old _ (by omega))
      (old _ hu) own next next1 parent parent1,
    map_blocks own next next1 parent owner]
  rfl

theorem hook_shift_commute {k : ℕ} {T : Tile k} (B : HeaderBase T) (a c d : ℕ)
    (ac : a<c) (above : T.chart.v+2<a) {r : Row×ℕ} {q : ℕ} (hr : r∈T.band q) :
    mapRow (rename T.chart.u T.chart.v a c) (mapRow (sh T.chart.parent d) r)=
      mapRow (sh (c+2) d) (mapRow (rename T.chart.u T.chart.v a c) r) := by
  let f := rename T.chart.u T.chart.v a c
  have uv := T.chart.head_order
  have p := B.parent_eq
  suffices h : ∀ x∈r.1,f (sh T.chart.parent d x)=sh (c+2) d (f x) by
    simp only [mapRow,List.map_map]
    congr 1
    exact List.map_congr_left h
  intro x hx
  have nm := Tile.band_named T q r hr x hx
  by_cases below : x<T.chart.parent
  · have lo : f x<c+2 := by
      rcases nm with h|rfl|rfl|h
      · simp [f,rename,h]
        omega
      · simp [f,rename]; omega
      · simp [f,rename,show ¬T.chart.v<T.chart.u by omega,show T.chart.v≠T.chart.u by omega]
      · have e : x=T.chart.v+1 := by omega
        rw [e]
        have y : f (T.chart.v+1)=c+1 := by simpa only [Nat.add_zero] using affine uv 0
        rw [y]
        omega
    rw [show sh T.chart.parent d x=x from if_pos below,show sh (c+2) d (f x)=f x from if_pos lo]
  · have shift (i : ℕ) (hi : T.chart.parent ≤ i) : f i=c+1+i-(T.chart.v+1) := by
      simp [f,rename,show ¬i<T.chart.u by omega,show i≠T.chart.u by omega,show i≠T.chart.v by omega]
    have fx := shift x (by omega)
    have fx' := shift (x+d) (by omega)
    rw [show sh T.chart.parent d x=x+d from if_neg below,fx',fx]
    unfold sh
    rw [if_neg (by omega)]
    omega

theorem header_blocks_map {k : ℕ} {T : Tile k} (B : HeaderBase T)
    (P : Pat) (a c : ℕ) (st : Stable P) (addr : P.length+1=c) (ac : a<c)
    (keep : T.chart.older<+:P) (above : T.chart.v+2<a) (q t : ℕ) :
    ((T.layout q).blocks T.chart.parent t).map (mapRow (rename T.chart.u T.chart.v a c))=
      let U := rehead B P a c st addr ac keep above
      (U.layout q).blocks U.chart.parent t := by
  let U := rehead B P a c st addr ac keep above
  let f := rename T.chart.u T.chart.v a c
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
      ←hook_band_map B P a c st addr ac keep above,List.map_map,List.map_map]
    apply List.map_congr_left
    intro r hr
    exact hook_shift_commute B a c _ ac above hr

theorem header_read {k : ℕ} {T : Tile k} (B : HeaderBase T) (q t : ℕ)
    (P : Pat) (a c : ℕ) (st : Stable P) (addr : P.length+1=c) (ac : a<c)
    (keep : T.chart.older<+:P) (above : T.chart.v+2<a)
    (frozen : T.frozen q t<+:P) :
    let U := rehead B P a c st addr ac keep above
    Replay 1 (newPrefix (T.atCopy q t).chart P a c) (U.frozen q t) := by
  let U := rehead B P a c st addr ac keep above
  let Q := caller T P a c
  let S := headerSlice B q t
  let p := (T.atCopy q t).chart.parent
  let f := rename T.chart.u T.chart.v a c
  have pre : 2≤P.length := (T.chart.base_in_older.trans keep).length_le
  have size : Q.length≠1 := by simp only [Q,caller,List.length_append,List.length_singleton]; omega
  have old : S.Present Q := (headerSlice_present B q t).extend (frozen.trans (List.prefix_append ..))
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
      header_blocks_map B P a c st addr ac keep above,←List.append_assoc]
    rfl
  have cp := hook_copy Q S T.chart.u T.chart.v p a c uv vp rfl hi old size bound
  rw [im] at cp
  have mv := M_of_triv cp (by
    intro r hr fit
    simpa only [List.append_nil,Tile.frozen] using U.stableCopies q t [] r hr fit)
  have good := case_of_copy size cp (by simp [hook]) (by simp [hook])
  rw [newPrefix_pair]
  exact .transient good mv (.done _)

end LogicUnity.CrossRepo.WideHeaderTileReturn

#print axioms LogicUnity.CrossRepo.WideHeaderTileReturn.header_read
