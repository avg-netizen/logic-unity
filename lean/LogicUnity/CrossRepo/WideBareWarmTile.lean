import LogicUnity.CrossRepo.WideBareWarmRead
import LogicUnity.CrossRepo.WideBareWarmAtom

/-! A tile is the unreadable boundary atom followed by a
finite word of warm blocks. Copies shift the atom's own
address, not the earlier named interval. -/
namespace LogicUnity.CrossRepo.WideBareWarmTile

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideBareWarmRead WideBareWarmReadMap WideBareWarmSource WideBareWarmAtom
open LogicUnity.CrossRepo.WideBareWarmFan WideNativeBottomSource WideWarmRibbon WideHeadCompletion
open LogicUnity.CrossRepo.WideWarmExit WideCompletionWord WideNormalizationTrace
open LogicUnity.CrossRepo.WideFirstHistory
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

structure Tile (k : ℕ) where
  chart : Chart k
  stamp : Stamp chart
  stableBefore : Stable stamp.atomPrefix
  baseBefore : base<+:stamp.atomPrefix
  fault : Fault stamp.atomPrefix stamp.s stamp.t stamp.p stamp.h

def Tile.atom {k : ℕ} (T : Tile k) : Row×ℕ :=
  atomAt T.stamp.s T.stamp.t T.stamp.p T.stamp.h T.chart.u T.chart.v T.chart.parent

def Tile.band {k : ℕ} (T : Tile k) (q : ℕ) : Pat :=
  [T.atom]++blocks T.chart.u T.chart.v T.chart.parent T.chart.owner k q

def width (k q : ℕ) : ℕ := 1+(3*k+5)*q

theorem Tile.band_length {k : ℕ} (T : Tile k) (q : ℕ) : (T.band q).length=width k q := by
  simp [Tile.band,blocks_length,width,Nat.add_comm]

def Tile.pattern {k : ℕ} (T : Tile k) (q : ℕ) : Pat :=
  (T.stamp.atomPrefix++T.band q)++[nodeRow T.chart.parent (T.chart.parent+width k q)]

theorem Tile.band_shape {k : ℕ} (T : Tile k) (q : ℕ) :
    T.stamp.atomPrefix++T.band q=T.chart.older++blocks T.chart.u T.chart.v T.chart.parent T.chart.owner k q := by
  rw [T.stamp.shape]
  simp only [Tile.band,Tile.atom,List.append_assoc]

theorem Tile.band_local {k : ℕ} (T : Tile k) (q : ℕ) :
    ∀ r∈T.band q,suitable r.1=true → Local (T.stamp.atomPrefix++T.band q) r := by
  intro r hr fit
  simp only [Tile.band,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|arch
  · simp [Tile.atom,atomAt,suitable] at fit
  · obtain ⟨j,_,rfl⟩ := blocks_odd _ _ _ _ _ _ r arch fit
    rw [T.band_shape]
    have len := T.chart.owner_at
    have gap := T.chart.owner_gap
    have pg := T.chart.parent_gap
    change (T.chart.parent≤T.chart.v+1) ∨ (T.chart.parent-1<
      (T.chart.older++blocks T.chart.u T.chart.v T.chart.parent T.chart.owner k q).length ∧
      completionPredecessor (T.chart.older++blocks T.chart.u T.chart.v T.chart.parent T.chart.owner k q)
        T.chart.parent≤T.chart.v+1)
    rw [WideAlternatingSeam.predecessor_append _ _ (by omega),T.chart.predecessor]
    exact Or.inr ⟨by simp only [List.length_append]; omega,le_rfl⟩

theorem Tile.band_bound {k : ℕ} (T : Tile k) (q : ℕ) :
    ∀ r∈T.band q,∀ x∈r.1,x≤T.chart.parent+(T.band q).length := by
  intro r hr x hx
  rw [T.band_length]
  have pg := T.chart.parent_gap
  have sb := T.stamp.head_older
  have st := T.stamp.atom_order
  have lo := T.stamp.anchors.1
  have hi := T.stamp.anchors.2
  have hu := T.chart.head_order
  have bof := T.stamp.base_owner
  simp only [Tile.band,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|arch
  · simp only [Tile.atom,atomAt,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold width
    omega
  · have n := blocks_entries _ _ _ _ _ _ r arch x hx
    unfold width
    omega

def Tile.layout {k : ℕ} (T : Tile k) (q : ℕ) : Layout :=
  suffixLayout T.chart.parent (T.band q) (by rw [T.band_length]; unfold width; omega) (T.band_bound q)

theorem Tile.layout_width {k : ℕ} (T : Tile k) (q : ℕ) :
    (T.layout q).width=width k q := T.band_length q

theorem Tile.stableCopies {k : ℕ} (T : Tile k) (q : ℕ) :
    ∀ j, Stable (T.stamp.atomPrefix++(T.layout q).blocks T.chart.parent j) := by
  intro j
  induction j with
  | zero => simpa only [Layout.blocks,List.append_nil] using T.stableBefore
  | succ j ih =>
    let D := (T.layout q).blocks T.chart.parent j
    have len : D.length=(T.layout q).width*j := (T.layout q).blocks_len le_rfl j
    rw [Layout.blocks,←List.append_assoc]
    apply stable_append_local ih
    intro r hr hs
    change r∈(T.band q).map (mapRow (sh T.chart.parent
      (T.chart.parent+(T.layout q).width*j-T.chart.parent))) at hr
    rw [show T.chart.parent+(T.layout q).width*j-T.chart.parent=D.length by rw [len,Nat.add_sub_cancel_left]] at hr
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hr
    have he := local_shift (D:=D) T.stamp.addr (T.band_local q s mem (by simpa [mapRow,suitable] using hs))
    change Local ((T.stamp.atomPrefix++D)++(T.band q).map (mapRow (sh T.chart.parent
      (T.chart.parent+(T.layout q).width*j-T.chart.parent)))) _
    rwa [show T.chart.parent+(T.layout q).width*j-T.chart.parent=D.length by rw [len,Nat.add_sub_cancel_left]]

theorem bareWarm_shift_all {u v p a k : ℕ} (uv : u<v) (vp : v+1<p) (pa : p≤a) (d : ℕ) :
    (bareWarm u v p a k).map (mapRow (sh p d))=bareWarm u v (p+d) (a+d) k := by
  have fix (x : ℕ) (h : x<p) : sh p d x=x := if_pos h
  have aff (x : ℕ) (hi : p≤x) : sh p d x=x+d := if_neg (not_lt.mpr hi)
  have hi (j : ℕ) : sh p d (a+j)=a+d+j := by rw [aff _ (by omega)]; omega
  unfold bareWarm
  simp only [List.map_append,List.map_singleton]
  rw [ribbonHead_map (c':=a+d+1) (fun i _=>by simpa only [Nat.add_assoc] using hi (1+i))]
  rw [tape_head_map (j':=a+d+3) (fun i _=>by simpa only [Nat.add_assoc] using hi (3+i))]
  rw [pair_head_map (j':=a+d+3+3*k) (fun i _=>by simpa only [Nat.add_assoc] using hi (3+3*k+i))]
  simp only [X_head,mapRow,List.map_cons,List.map_nil,fix u (by omega),fix v (by omega),
    fix (v+1) vp,aff p le_rfl,aff a pa,hi]

theorem blocks_shift_all {u v p a k : ℕ} (uv : u<v) (vp : v+1<p) (pa : p≤a) (d q : ℕ) :
    (blocks u v p a k q).map (mapRow (sh p d))=blocks u v (p+d) (a+d) k q := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [blocks,blocks,List.map_append,ih,bareWarm_shift_all uv vp (by omega)]
    rw [show a+(3*k+5)*j+d=a+d+(3*k+5)*j by omega]

theorem Tile.atom_shift {k : ℕ} (T : Tile k) (d : ℕ) :
    mapRow (sh T.chart.parent d) T.atom =
      atomAt T.stamp.s T.stamp.t T.stamp.p T.stamp.h T.chart.u T.chart.v (T.chart.parent+d) := by
  have vp := T.chart.parent_gap
  have uv := T.chart.head_order
  have st := T.stamp.atom_order
  have lo := T.stamp.head_older
  have ph := T.stamp.anchors.1
  have hu := T.stamp.anchors.2
  have fix (x : ℕ) (hx : x<T.chart.parent) : sh T.chart.parent d x=x := if_pos hx
  simp only [Tile.atom,atomAt,mapRow,List.map_cons,List.map_nil,fix T.stamp.s (by omega),
    fix T.stamp.t (by omega),fix (T.stamp.t+1) (by omega),fix T.stamp.p (by omega),
    fix T.stamp.h (by omega),fix T.chart.u (by omega),fix T.chart.v (by omega),
    fix (T.chart.v+1) vp]
  simp [sh,show ¬T.chart.parent+1<T.chart.parent by omega]
  omega

def Tile.frozen {k : ℕ} (T : Tile k) (q t : ℕ) : Pat :=
  T.stamp.atomPrefix++(T.layout q).blocks T.chart.parent t

def Tile.offset {k : ℕ} (T : Tile k) (q t : ℕ) : ℕ := width k q*t

theorem Tile.frozen_at {k : ℕ} (T : Tile k) (q t : ℕ) :
    (T.frozen q t).length+1=T.chart.parent+T.offset q t := by
  unfold Tile.frozen Tile.offset
  rw [List.length_append,(T.layout q).blocks_len (a:=T.chart.parent) (by rfl) t,T.layout_width]
  have := T.stamp.addr
  omega

theorem atom_pred {P D : Pat} {s t p H u v j : ℕ} (addr : P.length+1=j) :
    completionPredecessor (P++[atomAt s t p H u v j]++D) j=v+1 := by
  unfold completionPredecessor
  rw [List.append_assoc P,List.getD_append_right _ _ _ _ (by omega),show j-1-P.length=0 by omega]
  rfl

def Tile.chartAt {k : ℕ} (T : Tile k) (q t : ℕ) : Chart k where
  older := T.frozen q t++[mapRow (sh T.chart.parent (T.offset q t)) T.atom]
  u := T.chart.u
  v := T.chart.v
  parent := T.chart.parent+T.offset q t
  owner := T.chart.owner+T.offset q t
  head_order := T.chart.head_order
  parent_gap := T.chart.parent_gap.trans_le (by omega)
  owner_gap := Nat.add_lt_add_right T.chart.owner_gap _
  owner_at := by
    have sz := T.frozen_at q t
    have ow := T.stamp.base_owner
    simp only [List.length_append,List.length_singleton]
    omega
  stable := stable_even_suffix (T.stableCopies q t) (by simp [T.atom_shift,atomAt,suitable])
  predecessor := by
    rw [T.atom_shift]
    simpa only [List.append_nil] using atom_pred (D:=[]) (T.frozen_at q t)
  base_in_older := T.baseBefore.trans ((List.prefix_append ..).trans (List.prefix_append ..))

theorem Tile.layout_prefix {k : ℕ} (T : Tile k) (q t : ℕ) :
    T.band q<+:(T.layout q).blocks T.chart.parent (t+1) := by
  induction t with
  | zero =>
    rw [Layout.blocks]
    have sh0 : sh T.chart.parent 0=id := by funext x; simp [sh]
    have row0 : mapRow id=id := by funext r; cases r; simp [mapRow]
    simp [Layout.blocks,Tile.layout,suffixLayout,sh0,row0]
  | succ t ih =>
    rw [Layout.blocks]
    exact ih.trans (List.prefix_append ..)

theorem Tile.older_retained {k : ℕ} (T : Tile k) (q t : ℕ) :
    T.chart.older<+:(T.chartAt q t).older := by
  cases t with
  | zero =>
    have he : (T.chartAt q 0).older=T.chart.older := by
      rw [T.stamp.shape]
      simp [Tile.chartAt,Tile.frozen,Tile.offset,Layout.blocks,T.atom_shift]
    rw [he]
  | succ t =>
    have keep : T.stamp.atomPrefix++T.band q<+:T.frozen q (t+1) := by
      obtain ⟨D,h⟩ := T.layout_prefix q t
      exact ⟨D,by simp only [Tile.frozen,List.append_assoc,h]⟩
    have before : T.chart.older<+:T.stamp.atomPrefix++T.band q := by
      rw [T.band_shape]
      exact List.prefix_append ..
    exact (before.trans keep).trans (List.prefix_append ..)

def Tile.atCopy {k : ℕ} (T : Tile k) (q t : ℕ) : Tile k where
  chart := T.chartAt q t
  stamp := {
    atomPrefix := T.frozen q t
    s := T.stamp.s
    t := T.stamp.t
    p := T.stamp.p
    h := T.stamp.h
    d := T.stamp.d
    head_older := T.stamp.head_older
    anchors := T.stamp.anchors
    atom_order := T.stamp.atom_order
    firstHistory := T.stamp.firstHistory.extend (T.older_retained q t)
    addr := T.frozen_at q t
    shape := by simp only [Tile.chartAt,T.atom_shift]
    base_owner := by simp only [Tile.chartAt]; rw [T.stamp.base_owner]; omega
  }
  stableBefore := T.stableCopies q t
  baseBefore := T.baseBefore.trans (List.prefix_append ..)
  fault := T.fault.extend (List.prefix_append ..)

theorem Tile.copy_snoc {k : ℕ} (T : Tile k) (q t : ℕ) :
    T.stamp.atomPrefix++(T.layout q).blocks T.chart.parent (t+1)=
      (T.atCopy q t).stamp.atomPrefix++(T.atCopy q t).band q := by
  rw [Layout.blocks,←List.append_assoc]
  have e : T.chart.parent+(T.layout q).width*t-T.chart.parent=T.offset q t := by
    rw [Nat.add_sub_cancel_left,T.layout_width,Tile.offset]
  change T.frozen q t++(T.band q).map (mapRow (sh T.chart.parent
    (T.chart.parent+(T.layout q).width*t-T.chart.parent)))=_
  rw [e]
  unfold Tile.band
  rw [List.map_append, List.map_singleton,T.atom_shift]
  rw [blocks_shift_all T.chart.head_order T.chart.parent_gap T.chart.owner_gap.le]
  rfl

theorem Tile.opens {k : ℕ} (T : Tile k) (q m : ℕ) :
    E (T.pattern q) (m+1)=some ((T.atCopy q (Chart.extra m)).stamp.atomPrefix++
      (T.atCopy q (Chart.extra m)).band q) := by
  have pos : 0<(T.band q).length := by rw [T.band_length]; unfold width; omega
  have j := T.stamp.addr
  have len : 2≤T.stamp.atomPrefix.length := T.baseBefore.length_le
  have he := E_suffix T.stamp.addr (show 3≤T.chart.parent by omega) pos (T.band_bound q)
    (T.chart.parent+width k q) (m+1)
  have count : Chart.extra m+1=2^(m+1) := by
    unfold Chart.extra
    have := Nat.two_pow_pos (m+1)
    omega
  change E (T.pattern q) (m+1)=some (T.stamp.atomPrefix++(T.layout q).blocks T.chart.parent (2^(m+1))) at he
  rwa [←count,T.copy_snoc] at he

theorem Tile.is_limit {k : ℕ} (T : Tile k) (q : ℕ) : case (T.pattern q)=.limit := by
  obtain ⟨D,eq⟩ := T.baseBefore.trans (List.prefix_append T.stamp.atomPrefix (T.band q))
  unfold Tile.pattern
  rw [←eq,case_node]
  simp [show T.chart.parent≠0 by have := T.chart.parent_gap; omega]

theorem Tile.open_last {k : ℕ} (T : Tile k) (q m : ℕ) :
    let R := T.atCopy (q+1) (Chart.extra m)
    let C := R.chart.copy q
    E (T.pattern (q+1)) (m+1)=some (C.older++C.window) := by
  let R := T.atCopy (q+1) (Chart.extra m)
  have op := T.opens (q+1) m
  change E (T.pattern (q+1)) (m+1)=some (R.stamp.atomPrefix++R.band (q+1)) at op
  rw [R.band_shape,←layout_blocks R.chart,R.chart.copy_snoc] at op
  exact op

theorem Tile.zero_rank {k : ℕ} (T : Tile k) {α : Ordinal.{0}} :
    HasRankRaw (T.pattern 0) α ↔ HasRankRaw T.stamp.atomPrefix α := by
  have anchors := T.stamp.anchors
  simpa only [Tile.pattern,Tile.band,blocks,List.append_nil,width,Nat.mul_zero,Nat.add_zero,
    Tile.atom] using lone_atom_rank T.fault anchors.1.le anchors.2 T.chart.head_order
      T.chart.parent_gap T.stamp.addr T.baseBefore

end LogicUnity.CrossRepo.WideBareWarmTile
#print axioms LogicUnity.CrossRepo.WideBareWarmTile.Tile.open_last
