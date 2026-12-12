import LogicUnity.CrossRepo.WideHeaderTicket

/-! The active and recalled moves preserve the entire live
ticket stack. Each rule realizes the corresponding decrease
of the abstract header stack budget. -/
namespace LogicUnity.CrossRepo.WideHeaderTicketMove

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmTileReturn WideBareWarmRead WideBareWarmFan
open LogicUnity.CrossRepo.WideHeaderTileView WideHeaderRoom WideHeaderRequest WideHeaderLanding
open LogicUnity.CrossRepo.WideHeaderTicket WideHeaderRecall WideWarmSweep WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideCompletionWord
open LogicUnity.CrossRepo.WideFirstHistory
open LogicUnity.CrossRepo.WideHeaderStackBudget WideWarmSweepSource WideEarlyBodyOrigin

def spawn {r : ℕ} {root : Tag} (X : Active r root) (q m : ℕ)
    (L : Landing X.tile q m) : Active r root where
  tile := L.tile
  base := L.base
  book := .link X.tile X.base q (Chart.extra m) X.book
  kept := by
    have toP : (previous X.tile q m).chart.older<+:L.prefixRows := L.earlier
    have first : L.prefixRows<+:L.base.beforeCompanion := List.prefix_append ..
    have old : X.tile.chart.older<+:L.base.beforeCompanion :=
      ((X.tile.older_retained (q+1) (Chart.extra m)).trans toP).trans first
    have fr : X.tile.frozen (q+1) (Chart.extra m)<+:L.base.beforeCompanion :=
      ((List.prefix_append ..).trans toP).trans first
    have base : X.base.beforeCompanion<+:X.tile.chart.older := by
      rw [X.tile.stamp.shape,X.base.shape]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    exact ⟨old,fr,X.book.extend X.kept (base.trans old)⟩
  ready := stable_even_suffix L.ready (by simp [firstRow,X_head,suitable])
  origin := by
    change BodySource (L.prefixRows++[_]).dropLast L.a
    rw [List.dropLast_concat]
    exact L.origin
  early := by
    intro eq
    change EarlySource (L.prefixRows++[_]).dropLast L.a
    rw [List.dropLast_concat]
    exact L.early X.base eq
  words := q
  oldU := X.tile.chart.u
  oldV := X.tile.chart.v
  entryPrefix := X.entryPrefix
  entryKept := by
    have p : X.base.beforeCompanion<+:X.tile.chart.older := by
      rw [X.tile.stamp.shape,X.base.shape]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    exact (X.entryKept.trans p).trans (((X.tile.older_retained (q+1) (Chart.extra m)).trans L.earlier).trans
      (List.prefix_append ..))
  tileOrigin := by
    change TileOrigin r (L.prefixRows++[_]).dropLast L.a q X.tile.chart.u X.tile.chart.v root X.entryPrefix
    rw [List.dropLast_concat]
    exact .archived X.tile X.base X.provenance (Chart.extra m) L.site
  cold := by
    intro dry _
    have z : Chart.extra m=0 := dry.1
    unfold Chart.extra at z
    rw [pow_succ] at z
    have h := Nat.two_pow_pos m
    omega
  oldRow := by
    change L.prefixRows++[firstRow X.tile.chart.u X.tile.chart.v L.a L.c]=
      (L.prefixRows++[firstRow X.tile.chart.u X.tile.chart.v L.a L.c]).dropLast++
        [firstRow X.tile.chart.u X.tile.chart.v L.a L.c]
    rw [List.dropLast_concat]

theorem spawn_keep {r : ℕ} {root : Tag} (X : Active r root) (q m : ℕ)
    (L : Landing X.tile q m) : X.base.beforeCompanion<+:(spawn X q m L).base.beforeCompanion := by
  have step : X.base.beforeCompanion<+:X.tile.chart.older := by
    rw [X.tile.stamp.shape,X.base.shape]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  exact (step.trans ((X.tile.older_retained (q+1) (Chart.extra m)).trans L.earlier)).trans (List.prefix_append ..)

theorem spawn_open {r : ℕ} {root : Tag} (X : Active r root) (q m : ℕ)
    (h : X.words=q+1) (L : Landing X.tile q m) :
    E X.pattern (m+1)=some ((live X.tile q m).older++(live X.tile q m).window) := by
  unfold Active.pattern
  rw [h]
  exact L.open

theorem spawn_replay {r : ℕ} {root : Tag} (X : Active r root) (q m : ℕ)
    (L : Landing X.tile q m) :
    Replay (7*r+1+((previous X.tile q m).stamp.d+3))
      ((live X.tile q m).older++(live X.tile q m).window) (spawn X q m L).pattern :=
  L.replay

theorem spawn_budget {r : ℕ} {root : Tag} (X : Active r root) (q m : ℕ)
    (h : X.words=q+1) (L : Landing X.tile q m) :
    Step (spawn X q m L).jobs X.jobs := by
  unfold Active.jobs
  rw [h]
  exact .branch q (Chart.extra m) X.book.jobs

def packed {r : ℕ} {root tag : Tag} {D : Book r root tag} (F : CallData D) : Calling r root :=
  ⟨tag,D,F⟩

def room {r : ℕ} {root : Tag} {T : Tile (2*r)} {B : HeaderBase T} {q t : ℕ}
    {rest : Book r root (baseTag B)} (F : CallData (.link T B q t rest)) : Room T where
  prefixRows := F.prefixRows
  a := F.a
  c := F.c
  d := F.d
  stable := F.stable
  addr := F.addr
  order := F.order
  history := F.first
  keep := F.kept.1
  above := F.prior

def pop {r : ℕ} {root : Tag} {T : Tile (2*r)} {B : HeaderBase T} {q : ℕ}
    {rest : Book r root (baseTag B)} (F : CallData (.link T B q 0 rest)) : Calling r root :=
  packed (D:=rest) {
    prefixRows := F.prefixRows
    a := F.a
    c := F.c
    d := F.d
    stable := F.stable
    addr := F.addr
    order := F.order
    first := F.first
    origin := F.origin
    early := F.early
    oldU := F.oldU
    oldV := F.oldV
    entryPrefix := F.entryPrefix
    entryKept := F.entryKept
    tileOrigin := F.tileOrigin
    cold := fun dry=>F.cold ⟨rfl,dry⟩
    oldRow := F.oldRow
    kept := F.kept.2.2
    prior := by
      have h := B.old_cut
      have g := B.head_gap
      have uv := T.chart.head_order
      have h' : T.chart.v+2<F.a := F.prior
      change B.t+2<F.a
      omega
  }

theorem pop_replay {r : ℕ} {root : Tag} {T : Tile (2*r)} {B : HeaderBase T} {q : ℕ}
    {rest : Book r root (baseTag B)} (F : CallData (.link T B q 0 rest)) :
    Replay 1 (packed F).pattern (pop F).pattern := by
  have h := read_in_room B (room F) (q+1) 0 F.kept.2.1
  change Replay 1 (F.prefixRows++[hook T.chart.u T.chart.v (T.atCopy (q+1) 0).chart.parent F.a F.c])
    (F.prefixRows++[hook B.s B.t B.readStop F.a F.c])
  simpa only [Tile.frozen,Layout.blocks,List.append_nil,reheadIn,baseRows,Room.call,room] using h

theorem pop_budget {r : ℕ} {root : Tag} {T : Tile (2*r)} {B : HeaderBase T} {q : ℕ}
    {rest : Book r root (baseTag B)} (F : CallData (.link T B q 0 rest)) :
    Step (pop F).jobs (packed F).jobs := .exhausted q rest.jobs

def copiedTile {r : ℕ} {root : Tag} {T : Tile (2*r)} {B : HeaderBase T} {q t : ℕ}
    {rest : Book r root (baseTag B)} (F : CallData (.link T B q t rest)) : Tile (2*r) :=
  reheadIn B (room F)

structure Reply {r : ℕ} {root : Tag} {T : Tile (2*r)} {B : HeaderBase T} {q t : ℕ}
    {rest : Book r root (baseTag B)} (F : CallData (.link T B q (t+1) rest)) where
  active : Active r root
  count : ℕ
  replay : Replay count (packed F).pattern active.pattern
  smaller : Step active.jobs (packed F).jobs
  retained : F.prefixRows<+:active.base.beforeCompanion
  entry : active.entryPrefix=F.entryPrefix

/-- A live saved header can answer any physically certified room.
No claim that the room was itself made by an active warm sweep
is needed. The original root, entry prefix and remaining book
are retained, so the newly produced active state is fully typed. -/
structure RoomReply {r : ℕ} {root : Tag} {T : Tile (2*r)} (B : HeaderBase T)
    (q t : ℕ) (rest : Book r root (baseTag B)) (F : Room T) (entryPrefix : Pat) where
  active : Active r root
  count : ℕ
  replay : Replay count (F.call (q+1) (t+1)) active.pattern
  smaller : Step active.jobs (.pending q (t+1)::rest.jobs)
  retained : F.prefixRows<+:active.base.beforeCompanion
  entry : active.entryPrefix=entryPrefix

theorem answer_room {r : ℕ} {root : Tag} {T : Tile (2*r)} (B : HeaderBase T)
    (q t : ℕ) (rest : Book r root (baseTag B)) (F : Room T)
    (keptCopies : T.frozen (q+1) (t+1)<+:F.prefixRows)
    (keptRest : rest.kept F.prefixRows) (entryPrefix : Pat) (entryKept : entryPrefix<+:F.prefixRows) :
    Nonempty (RoomReply B q t rest F entryPrefix) := by
  let U := reheadIn B F
  let B' := reheadIn_base B F
  let V := U.atCopy (q+1) t
  let C := V.chart.copy q
  have copy : Replay 1 (F.call (q+1) (t+1)) (U.frozen (q+1) (t+1)) :=
    read_in_room B F (q+1) (t+1) keptCopies
  rw [recall_last] at copy
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,sweep,src,zero,site⟩ := linked_sweep C
  have old := retained_older V.chart q keep
  have top : C.owner+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  have vp : V.chart.parent<C.owner := C.owner_gap
  have par : V.chart.v+1<V.chart.parent := V.chart.parent_gap
  have high : V.chart.v+2<a := by omega
  have before : V.chart.parent<a := by omega
  let W := returned V P a c st len ac old high
  let Wbase := returned_base V P a c st len ac old high before
  have beforeP : P<+:Wbase.beforeCompanion := List.prefix_append ..
  have ord : U.chart.older<+:Wbase.beforeCompanion :=
    ((U.older_retained (q+1) t).trans old).trans beforeP
  have fr : U.frozen (q+1) t<+:Wbase.beforeCompanion :=
    ((List.prefix_append ..).trans old).trans beforeP
  have callerKeep : F.prefixRows<+:U.chart.older :=
    (List.prefix_append ..).trans (List.prefix_append ..)
  let oldBook : Provenance B' :=
    ⟨root,rest,rest.extend keptRest callerKeep,entryPrefix,entryKept.trans callerKeep⟩
  let Y : Active r root := {
    tile := W
    base := Wbase
    book := .link U B' q t rest
    kept := ⟨ord,fr,rest.extend keptRest (callerKeep.trans ord)⟩
    ready := stable_even_suffix st (by simp [firstRow,X_head,suitable])
    origin := by
      change BodySource (P++[_]).dropLast a
      rw [List.dropLast_concat]
      exact src
    early := by
      intro eq
      change EarlySource (P++[_]).dropLast a
      rw [List.dropLast_concat]
      have info := zero eq
      subst r
      exact .archived U B' (q+1) t q info.1 info.2
    words := q
    oldU := U.chart.u
    oldV := U.chart.v
    entryPrefix := entryPrefix
    entryKept := (entryKept.trans callerKeep).trans ord
    tileOrigin := by
      change TileOrigin r (P++[_]).dropLast a q U.chart.u U.chart.v root entryPrefix
      rw [List.dropLast_concat]
      exact .archived U B' oldBook t site
    cold := by
      intro dry qw
      change q=0 at qw
      have tz : t=0 := dry.1
      change ColdOrigin r (P++[_]).dropLast a U.chart.u U.chart.v root entryPrefix
      rw [List.dropLast_concat]
      change SiteBody P a r ((U.atCopy (q+1) t).chart.copy q).site at site
      rw [qw,tz,Nat.zero_add] at site
      exact .archived U B' oldBook dry.2 site
    oldRow := by
      change P++[firstRow U.chart.u U.chart.v a c]=(P++[firstRow U.chart.u U.chart.v a c]).dropLast++
        [firstRow U.chart.u U.chart.v a c]
      rw [List.dropLast_concat]
  }
  obtain ⟨fin,_⟩ := return_limit V.stamp q e P a c early late st len ac keep
  refine ⟨⟨Y,1+(7*r+1)+(V.stamp.d+3),?_,.recall q t rest.jobs,callerKeep.trans ord,rfl⟩⟩
  change Replay _ _ ((returned V P a c st len ac old high).pattern q)
  rw [returned_pattern]
  exact (copy.append sweep).append fin

theorem answer {r : ℕ} {root : Tag} {T : Tile (2*r)} {B : HeaderBase T} {q t : ℕ}
    {rest : Book r root (baseTag B)} (F : CallData (.link T B q (t+1) rest)) :
    Nonempty (Reply F) := by
  obtain ⟨R⟩ := answer_room B q t rest (room F) F.kept.2.1 F.kept.2.2 F.entryPrefix F.entryKept
  exact ⟨⟨R.active,R.count,R.replay,R.smaller,R.retained,R.entry⟩⟩

end LogicUnity.CrossRepo.WideHeaderTicketMove

#print axioms LogicUnity.CrossRepo.WideHeaderTicketMove.answer
