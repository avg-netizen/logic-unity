import LogicUnity.CrossRepo.WideHeaderRequest

/-! A fresh tile's companion lies immediately before its
atom. A shifted tile retains that companion and exactly
the complete earlier tiles indicated by its copy count. -/
namespace LogicUnity.CrossRepo.WideHeaderTileView

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideBareWarmHeaders WideBareWarmTileReturn WideBareWarmTile
open LogicUnity.CrossRepo.WideBareWarmSource WideBareWarmFan WideBareWarmAtom
open LogicUnity.CrossRepo.WideNativeWarmReduce WideArchiveStore
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideWarmExit WideHeaderRequest
open LogicUnity.CrossRepo.WideCompletionWord
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideBareWarmRead (newPrefix)

structure HeaderBase {k : ℕ} (T : Tile k) where
  beforeCompanion : Pat
  s : ℕ
  t : ℕ
  readStop : ℕ
  head_order : s<t
  old_cut : t+1<readStop
  head_gap : readStop<T.chart.u
  atV : beforeCompanion.length+1=T.chart.v+1
  parent_eq : T.chart.parent=T.chart.v+2
  shape : T.stamp.atomPrefix=beforeCompanion++[hook s t readStop T.chart.u T.chart.v]

def initial_base {P : Pat} {C : WideReadChart.Chart P} {N : Native C.source C.u C.v C.parent}
    {a : Args} (R : Returned C N a) : HeaderBase (initial R) where
  beforeCompanion := R.prefixRows++[firstRow C.anchor C.site R.anchor R.caller]
  s := C.anchor
  t := C.site
  readStop := (cold C N a.1 a.2.1 a.2.2).owner+1
  head_order := C.siteAbove
  old_cut := by
    have h := (cold C N a.1 a.2.1 a.2.2).owner_lo
    omega
  head_gap := by
    have h := R.anchor_after
    change (cold C N a.1 a.2.1 a.2.2).owner+1<R.anchor
    unfold WideNativeEchoSource.echoHi at h
    omega
  atV := by
    change (R.prefixRows++[_]).length+1=R.caller+1
    simp [R.addr]
  parent_eq := rfl
  shape := by
    simp [initial,actual_stamp,actual,evens,evenHead,firstRow,X_head,hook,
      List.range_succ,List.range',List.append_assoc]

def returned_base {k : ℕ} (T : Tile k) (P : Pat) (a c : ℕ)
    (ready : Stable P) (len : P.length+1=c) (ac : a<c)
    (retain : T.chart.older<+:P) (above : T.chart.v+2<a) (before : T.chart.parent<a) :
    HeaderBase (returned T P a c ready len ac retain above) where
  beforeCompanion := P++[firstRow T.chart.u T.chart.v a c]
  s := T.chart.u
  t := T.chart.v
  readStop := T.chart.parent
  head_order := T.chart.head_order
  old_cut := T.chart.parent_gap
  head_gap := before
  atV := by
    change (P++[_]).length+1=c+1
    simp [len]
  parent_eq := rfl
  shape := newPrefix_pair T.chart P a c

def headerSlice {k : ℕ} {T : Tile k} (B : HeaderBase T) (q t : ℕ) : Slice :=
  ⟨T.chart.v+1,[hook B.s B.t B.readStop T.chart.u T.chart.v]++
    (T.layout q).blocks T.chart.parent t⟩

theorem headerSlice_present {k : ℕ} {T : Tile k} (B : HeaderBase T) (q t : ℕ) :
    (headerSlice B q t).Present (T.frozen q t) := by
  refine ⟨B.beforeCompanion,[],B.atV,?_⟩
  rw [Tile.frozen,B.shape]
  simp [headerSlice,List.append_assoc]

theorem headerSlice_stop {k : ℕ} {T : Tile k} (B : HeaderBase T) (q t : ℕ) :
    (headerSlice B q t).stop=(T.atCopy q t).chart.parent := by
  have len := (T.layout q).blocks_len (a:=T.chart.parent) (by rfl) t
  simp only [headerSlice,Slice.stop,List.length_append,List.length_cons,List.length_nil,len,
    T.layout_width,Tile.atCopy,Tile.chartAt,Tile.offset]
  have ea := B.parent_eq
  omega

def named (u v x : ℕ) : Prop := x<u ∨ x=u ∨ x=v ∨ v+1≤x

theorem Tile.band_named {k : ℕ} (T : Tile k) (q : ℕ) :
    ∀ r∈T.band q,∀ x∈r.1,named T.chart.u T.chart.v x := by
  intro r hr x hx
  have hu := T.chart.head_order
  have pa := T.chart.parent_gap
  have old := T.stamp.head_older
  have st := T.stamp.atom_order
  have ⟨a,b⟩ := T.stamp.anchors
  have pc := T.stamp.base_owner
  simp only [Tile.band,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|arch
  · simp only [Tile.atom,atomAt,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold named
    omega
  · have n := blocks_entries _ _ _ _ _ _ r arch x hx
    unfold named
    omega

theorem layout_named {k : ℕ} (T : Tile k) (q t : ℕ) :
    ∀ r∈(T.layout q).blocks T.chart.parent t,∀ x∈r.1,named T.chart.u T.chart.v x := by
  induction t with
  | zero => simp [Layout.blocks]
  | succ t ih =>
    intro r hr x hx
    rw [Layout.blocks] at hr
    rcases List.mem_append.mp hr with old|new
    · exact ih r old x hx
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp new
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have h := Tile.band_named T q s hs j hj
      have pa := T.chart.parent_gap
      unfold named sh at *
      split_ifs <;> omega

theorem layout_bound {k : ℕ} (T : Tile k) (q t : ℕ) :
    ∀ r∈(T.layout q).blocks T.chart.parent t,∀ x∈r.1,
      x≤T.chart.parent+(T.layout q).width*t := by
  induction t with
  | zero => simp [Layout.blocks]
  | succ t ih =>
    intro r hr x hx
    rw [Layout.blocks] at hr
    rcases List.mem_append.mp hr with old|new
    · have h := ih r old x hx
      rw [Nat.mul_succ]
      omega
    · have h := (T.layout q).bound (T.chart.parent+(T.layout q).width*t)
        (by change T.chart.parent≤_; omega) r new x hx
      rw [Nat.mul_succ]
      omega

theorem headerSlice_names {k : ℕ} {T : Tile k} (B : HeaderBase T) (q t : ℕ) :
    ∀ r∈(headerSlice B q t).rows,∀ x∈r.1,
      x≤(headerSlice B q t).stop ∧ named T.chart.u T.chart.v x := by
  intro r hr x hx
  have a := B.parent_eq
  have bv := T.chart.head_order
  have go := B.head_order
  have cut := B.old_cut
  have old := B.head_gap
  have w := headerSlice_stop B q t
  have farther : T.chart.parent≤(T.atCopy q t).chart.parent := by
    change _≤T.chart.parent+T.offset q t
    omega
  simp only [headerSlice,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|tape
  · simp only [hook,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold named
    omega
  · refine ⟨?_,layout_named T q t r tape x hx⟩
    have bd := layout_bound T q t r tape x hx
    rw [T.layout_width] at bd
    rw [w]
    change _≤T.chart.parent+T.offset q t
    exact bd

end LogicUnity.CrossRepo.WideHeaderTileView

#print axioms LogicUnity.CrossRepo.WideHeaderTileView.headerSlice_present
#print axioms LogicUnity.CrossRepo.WideHeaderTileView.headerSlice_names
