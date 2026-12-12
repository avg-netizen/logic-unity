import LogicUnity.CrossRepo.WideHeaderCountdown
import LogicUnity.CrossRepo.WideEarlyBodyOrigin

/-! A positive tile contraction records which frozen copies a
terminal header will read. At the last block, the terminal
prefix is literally a certified header countdown. -/
namespace LogicUnity.CrossRepo.WideHeaderLanding

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmRead WideBareWarmFan
open LogicUnity.CrossRepo.WideHeaderTileView WideHeaderCountdown WideWarmSweep WideNormalizationTrace
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.WideWarmSweepSource WideEarlyBodyOrigin

def previous {r : ℕ} (T : Tile (2*r)) (q m : ℕ) : Tile (2*r) :=
  T.atCopy (q+1) (Chart.extra m)

def live {r : ℕ} (T : Tile (2*r)) (q m : ℕ) : Chart (2*r) :=
  (previous T q m).chart.copy q

structure Landing {r : ℕ} (T : Tile (2*r)) (q m : ℕ) where
  prefixRows : Pat
  a : ℕ
  c : ℕ
  ready : Stable prefixRows
  addr : prefixRows.length+1=c
  increasing : a<c
  earlier : (previous T q m).chart.older<+:prefixRows
  high : (previous T q m).chart.v+2<a
  before : (previous T q m).chart.parent<a
  origin : BodySource prefixRows a
  early : ∀ B : HeaderBase T,r=0→EarlySource prefixRows a
  site : SiteBody prefixRows a r (live T q m).site
  replay : Replay (7*r+1+((previous T q m).stamp.d+3))
    ((live T q m).older++(live T q m).window)
    ((returned (previous T q m) prefixRows a c ready addr increasing earlier high).pattern q)

def Landing.tile {r q m : ℕ} {T : Tile (2*r)} (L : Landing T q m) : Tile (2*r) :=
  returned (previous T q m) L.prefixRows L.a L.c L.ready L.addr L.increasing L.earlier L.high

def Landing.base {r q m : ℕ} {T : Tile (2*r)} (L : Landing T q m) : HeaderBase L.tile :=
  returned_base (previous T q m) L.prefixRows L.a L.c L.ready L.addr L.increasing L.earlier L.high L.before

theorem landing_exists {r : ℕ} (T : Tile (2*r)) (q m : ℕ) : Nonempty (Landing T q m) := by
  let R := previous T q m
  let C := live T q m
  obtain ⟨e,P,a,c,early,late,ready,len,ac,keep,run,src,zero,site⟩ := linked_sweep C
  have ea : C.owner+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  have before : R.chart.parent<a := by
    have pg : R.chart.parent<C.owner := C.owner_gap
    omega
  have high : R.chart.v+2<a := by have := R.chart.parent_gap; omega
  have old := retained_older R.chart q keep
  obtain ⟨fin,_⟩ := return_limit R.stamp q e P a c early late ready len ac keep
  have earlyBody (B : HeaderBase T) (h : r=0) : EarlySource P a := by
    have info := zero h
    subst r
    exact .archived T B (q+1) (Chart.extra m) q info.1 info.2
  refine ⟨⟨P,a,c,ready,len,ac,old,high,before,src,earlyBody,site,?_⟩⟩
  rw [returned_pattern]
  exact run.append fin

noncomputable def pick {r : ℕ} (T : Tile (2*r)) (q m : ℕ) : Landing T q m :=
  Classical.choice (landing_exists T q m)

theorem Landing.open {r q m : ℕ} {T : Tile (2*r)} (L : Landing T q m) :
    E (T.pattern (q+1)) (m+1)=some ((live T q m).older++(live T q m).window) :=
  T.open_last q m

def Landing.last_call {r m : ℕ} {T : Tile (2*r)} (L : Landing T 0 m) (B : HeaderBase T) :
    Call r (Chart.extra m) where
  tile := T
  header := B
  prefixRows := L.prefixRows
  a := L.a
  c := L.c
  stable := L.ready
  addr := L.addr
  increasing := L.increasing
  older := (T.older_retained 1 (Chart.extra m)).trans L.earlier
  high := L.high
  frozen := (List.prefix_append ..).trans L.earlier

theorem Landing.last_numeric {r m : ℕ} {T : Tile (2*r)} (L : Landing T 0 m) (B : HeaderBase T)
    {α : Ordinal.{0}} : HasRankRaw (L.tile.pattern 0) α ↔ HasRankRaw (exposed (Chart.extra m) (L.last_call B)) α :=
  L.tile.zero_rank.trans (exact_header (Chart.extra m) (L.last_call B))

theorem landing_numeric {r : ℕ} (T : Tile (2*r)) (q : ℕ) {α : Ordinal.{0}} :
    HasRankRaw (T.pattern (q+1)) α ↔
      ∃ f : ℕ→Ordinal.{0},(∀ m,HasRankRaw ((pick T q m).tile.pattern q) (f m)) ∧ α=⨆ m,f m :=
  limit_rank_iff_replay (T.is_limit (q+1)) (fun m=>(pick T q m).open) (fun m=>(pick T q m).replay)

end LogicUnity.CrossRepo.WideHeaderLanding

#print axioms LogicUnity.CrossRepo.WideHeaderLanding.Landing.last_numeric
