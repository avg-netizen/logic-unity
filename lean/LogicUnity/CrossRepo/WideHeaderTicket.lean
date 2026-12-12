import LogicUnity.CrossRepo.WideHeaderRoom
import LogicUnity.CrossRepo.WideHeaderBook

/-! A retained header carries a typed ticket to the exact
older slice. The stack indexes each ticket by the names
actually in its caller, not by syntactic resemblance. -/
namespace LogicUnity.CrossRepo.WideHeaderTicket

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmFan WideBareWarmTileReturn WideFirstHistory
open LogicUnity.CrossRepo.WideHeaderRequest WideHeaderTileView WideHeaderRoom WideHeaderLanding
open LogicUnity.CrossRepo.WideHeaderStackBudget WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideArchive (Slice)

theorem slice_trim {S : Slice} {P Q : Pat} (h : S.Present Q)
    (pq : P<+:Q) (end_before : S.stop≤P.length+1) : S.Present P := by
  obtain ⟨H,T,addr,shape⟩ := h
  obtain ⟨D,ext⟩ := pq
  let n := (H++S.rows).length
  have fit : n≤P.length := by unfold n Slice.stop at *; simp only [List.length_append]; omega
  have take : P.take n=H++S.rows := by
    calc
      P.take n=Q.take n := by rw [←ext,List.take_append_of_le_length fit]
      _=H++S.rows := by rw [shape,List.take_left]
  refine ⟨H,P.drop n,addr,?_⟩
  rw [←take,List.take_append_drop]

theorem first_trim {P Q : Pat} {u v d : ℕ} (H : FirstHistory Q u v d)
    (pq : P<+:Q) (end_before : v≤P.length) : FirstHistory P u v d := by
  induction H with
  | native lo uv read =>
    exact .native lo uv (slice_trim read pq (by simp [Slice.stop]; omega))
  | shifted prev lo hi read ih =>
    exact .shifted (ih (by omega)) lo hi (slice_trim read pq (by simp [Slice.stop]; omega))

structure Active (r : ℕ) (root : Tag) where
  tile : Tile (2*r)
  base : HeaderBase tile
  book : Book r root (baseTag base)
  kept : book.kept base.beforeCompanion
  ready : Stable base.beforeCompanion
  origin : WideWarmSweepSource.BodySource base.beforeCompanion.dropLast tile.chart.u
  early : r=0→WideEarlyBodyOrigin.EarlySource base.beforeCompanion.dropLast tile.chart.u
  words : ℕ
  oldU : ℕ
  oldV : ℕ
  entryPrefix : Pat
  entryKept : entryPrefix<+:base.beforeCompanion
  tileOrigin : WideEarlyBodyOrigin.TileOrigin r base.beforeCompanion.dropLast tile.chart.u words oldU oldV root entryPrefix
  cold : book.Dry→words=0→
    WideEarlyBodyOrigin.ColdOrigin r base.beforeCompanion.dropLast tile.chart.u oldU oldV root entryPrefix
  oldRow : base.beforeCompanion=base.beforeCompanion.dropLast++[firstRow oldU oldV tile.chart.u tile.chart.v]

def Active.provenance {r : ℕ} {root : Tag} (X : Active r root) : Provenance X.base := by
  have keeps : X.base.beforeCompanion<+:X.tile.chart.older := by
    rw [X.tile.stamp.shape,X.base.shape]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  exact ⟨root,X.book,X.book.extend X.kept keeps,X.entryPrefix,X.entryKept.trans keeps⟩

def Active.pattern {r : ℕ} {root : Tag} (X : Active r root) : Pat := X.tile.pattern X.words
def Active.jobs {r : ℕ} {root : Tag} (X : Active r root) : List Job := .active X.words::X.book.jobs

structure CallData {r : ℕ} {root tag : Tag} (D : Book r root tag) where
  prefixRows : Pat
  a : ℕ
  c : ℕ
  d : ℕ
  stable : Stable prefixRows
  addr : prefixRows.length=c
  order : a<c
  first : FirstHistory prefixRows a c d
  kept : D.kept prefixRows
  prior : tag.v+2<a
  origin : WideWarmSweepSource.BodySource prefixRows.dropLast a
  early : r=0→WideEarlyBodyOrigin.EarlySource prefixRows.dropLast a
  oldU : ℕ
  oldV : ℕ
  entryPrefix : Pat
  entryKept : entryPrefix<+:prefixRows
  tileOrigin : WideEarlyBodyOrigin.TileOrigin r prefixRows.dropLast a 0 oldU oldV root entryPrefix
  cold : D.Dry→WideEarlyBodyOrigin.ColdOrigin r prefixRows.dropLast a oldU oldV root entryPrefix
  oldRow : prefixRows=prefixRows.dropLast++[firstRow oldU oldV a c]

structure Calling (r : ℕ) (root : Tag) where
  tag : Tag
  book : Book r root tag
  data : CallData book

def Calling.pattern {r : ℕ} {root : Tag} (X : Calling r root) : Pat :=
  X.data.prefixRows++[hook X.tag.u X.tag.v X.tag.stop X.data.a X.data.c]

def Calling.jobs {r : ℕ} {root : Tag} (X : Calling r root) : List Job := X.book.jobs

def Active.caller {r : ℕ} {root : Tag} (X : Active r root) (zero : X.words=0) : Calling r root where
  tag := baseTag X.base
  book := X.book
  data := {
    prefixRows := X.base.beforeCompanion
    a := X.tile.chart.u
    c := X.tile.chart.v
    d := X.tile.stamp.d
    stable := X.ready
    addr := by have := X.base.atV; omega
    order := X.tile.chart.head_order
    first := by
      have pq : X.base.beforeCompanion<+:X.tile.chart.older := by
        rw [X.tile.stamp.shape,X.base.shape]
        exact (List.prefix_append ..).trans (List.prefix_append ..)
      exact first_trim X.tile.stamp.firstHistory pq (by have := X.base.atV; omega)
    kept := X.kept
    prior := by
      have lo := X.base.old_cut
      have hi := X.base.head_gap
      change X.base.t+2<X.tile.chart.u
      omega
    origin := X.origin
    early := X.early
    oldU := X.oldU
    oldV := X.oldV
    entryPrefix := X.entryPrefix
    entryKept := X.entryKept
    tileOrigin := zero ▸ X.tileOrigin
    cold := fun dry=>X.cold dry zero
    oldRow := X.oldRow
  }

theorem Active.zero_call {r : ℕ} {root : Tag} (X : Active r root) (h : X.words=0)
    {α : Ordinal.{0}} :
    HasRankRaw X.pattern α ↔ HasRankRaw (X.caller h).pattern α := by
  have move : X.pattern=X.tile.pattern 0 := congrArg X.tile.pattern h
  rw [move,X.tile.zero_rank,X.base.shape]
  rfl

end LogicUnity.CrossRepo.WideHeaderTicket

#print axioms LogicUnity.CrossRepo.WideHeaderTicket.Active.zero_call
