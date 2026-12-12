import LogicUnity.CrossRepo.WideHeaderTileReturn

/-! A header with archived one-block tiles consumes exactly
one tile per return. Once exhausted, only the older
companion request remains. This does not presume that older
requests form a globally well-founded system. -/
namespace LogicUnity.CrossRepo.WideHeaderCountdown

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmRead
open LogicUnity.CrossRepo.WideBareWarmFan WideWarmSweep WideNormalizationTrace
open LogicUnity.CrossRepo.WideBareWarmSource (blocks)
open LogicUnity.CrossRepo.WideHeaderTileView WideHeaderTileReturn WideHeaderRequest

structure Call (r t : ℕ) where
  tile : Tile (2*r)
  header : HeaderBase tile
  prefixRows : Pat
  a : ℕ
  c : ℕ
  stable : Stable prefixRows
  addr : prefixRows.length+1=c
  increasing : a<c
  older : tile.chart.older<+:prefixRows
  high : tile.chart.v+2<a
  frozen : tile.frozen 1 t<+:prefixRows

def Call.pattern {r t : ℕ} (X : Call r t) : Pat :=
  newPrefix (X.tile.atCopy 1 t).chart X.prefixRows X.a X.c

def Call.reheaded {r t : ℕ} (X : Call r t) : Tile (2*r) :=
  rehead X.header X.prefixRows X.a X.c X.stable X.addr X.increasing X.older X.high

theorem Call.replays {r t : ℕ} (X : Call r t) :
    Replay 1 X.pattern (X.reheaded.frozen 1 t) :=
  header_read X.header 1 t X.prefixRows X.a X.c X.stable X.addr X.increasing X.older X.high X.frozen

def Call.companion {r : ℕ} (X : Call r 0) : Pat :=
  caller X.tile X.prefixRows X.a X.c++[hook X.header.s X.header.t X.header.readStop X.a X.c]

theorem Call.finish {r : ℕ} (X : Call r 0) {α : Ordinal.{0}} :
    HasRankRaw X.pattern α ↔ HasRankRaw X.companion α := by
  have trace := X.replays
  have e : X.reheaded.frozen 1 0=X.companion := by
    simp [Call.reheaded,Call.companion,Tile.frozen,Layout.blocks,rehead,newBase]
  rw [e] at trace
  exact trace.rank_iff

theorem read_last {k : ℕ} (T : Tile k) (t : ℕ) :
    T.frozen 1 (t+1)=(T.atCopy 1 t).chart.older++(T.atCopy 1 t).chart.window := by
  let Z := T.atCopy 1 t
  unfold Tile.frozen
  rw [T.copy_snoc,Z.band_shape,blocks]
  simp [Chart.window,blocks,Z]

theorem Chart.copy_zero {k : ℕ} (C : Chart k) : C.copy 0=C := by
  cases C
  simp [Chart.copy,Layout.blocks]

theorem Call.advance {r t : ℕ} (X : Call r (t+1)) :
    ∃ Y : Call r t,∀ α : Ordinal.{0},HasRankRaw X.pattern α ↔ HasRankRaw Y.pattern α := by
  let U := X.reheaded
  let V := U.atCopy 1 t
  let C := V.chart
  have first := X.replays
  change Replay 1 X.pattern (U.frozen 1 (t+1)) at first
  rw [read_last] at first
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,sweep⟩ := C.sweep
  have warm : C.owner+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  have high : V.chart.v+2<a := by
    have h := C.owner_gap
    have p := C.parent_gap
    change V.chart.v+2<a
    change V.chart.parent<C.owner at h
    change V.chart.v+1<V.chart.parent at p
    omega
  have prior : V.chart.older<+:P := (List.prefix_append ..).trans keep
  have older : U.chart.older<+:P := (U.older_retained 1 t).trans prior
  have carry : U.frozen 1 t<+:P := (List.prefix_append ..).trans prior
  have early' : e=false → a=(V.chart.copy 0).owner+1 := by simpa only [Chart.copy_zero] using early
  have late' : e=true → (V.chart.copy 0).owner+1<a := by simpa only [Chart.copy_zero] using late
  have keep' : (V.chart.copy 0).site.preRows<+:P := by simpa only [Chart.copy_zero] using keep
  let R := returned V P a c st len ac prior high
  obtain ⟨last,_⟩ := return_limit V.stamp 0 e P a c early' late' st len ac keep'
  rw [Chart.copy_zero] at last
  have all := (first.append sweep).append last
  let base := rehead_base X.header X.prefixRows X.a X.c X.stable X.addr X.increasing X.older X.high
  let Y : Call r t := ⟨U,base,P,a,c,st,len,ac,older,high,carry⟩
  refine ⟨Y,fun α=>?_⟩
  have e₁ : R.pattern 0=nextLimit V.stamp P 0 a c := returned_pattern V P 0 a c st len ac prior high
  rw [←e₁] at all
  exact all.rank_iff.trans R.zero_rank

noncomputable def next {r t : ℕ} (X : Call r (t+1)) : Call r t := Classical.choose X.advance

noncomputable def exposed {r : ℕ} : (t : ℕ) → Call r t → Pat
  | 0,X => X.companion
  | t+1,X => exposed t (next X)

theorem exact_header {r : ℕ} : ∀ (t : ℕ) (X : Call r t) {α : Ordinal.{0}},
    HasRankRaw X.pattern α ↔ HasRankRaw (exposed t X) α
  | 0,X,_ => X.finish
  | t+1,X,α => (Classical.choose_spec X.advance α).trans (exact_header t (next X))

end LogicUnity.CrossRepo.WideHeaderCountdown

#print axioms LogicUnity.CrossRepo.WideHeaderCountdown.Call.advance
#print axioms LogicUnity.CrossRepo.WideHeaderCountdown.exact_header
