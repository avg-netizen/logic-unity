import LogicUnity.CrossRepo.WideHeaderTileEntry
import LogicUnity.CrossRepo.WideHeaderRoom
import LogicUnity.CrossRepo.WideCroppedHeadHistory

/-! A flat two-row header needs no fictitious atom:
its companion calls the one older hook literally. This
allows reentered tile callbacks to return to an old chart
without imposing a fresh fault hypothesis on the dry header. -/
namespace LogicUnity.CrossRepo.WideHeaderDryRead

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideHeaderRequest WideHeaderTileView WideHeaderTicket
open LogicUnity.CrossRepo.WideHeaderTicketMove WideHeaderMachine WideHeaderTileEntry WideHeaderLanding
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmFan WideFirstHistory WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)

structure Shell {k : ℕ} {T : Tile k} (B : HeaderBase T) (P : Pat) where
  before : Pat
  a : ℕ
  c : ℕ
  d : ℕ
  shape : P=before++[hook B.s B.t B.readStop a c]
  keep : B.beforeCompanion<+:before
  addr : before.length=c
  stable : Stable before
  order : a<c
  earlier : B.t+2<a
  history : FirstHistory before a c d

theorem Callback.shell {r w : ℕ} {T : Tile (2*r)} {B : HeaderBase T}
    (J : Callback B w) (stable0 : Stable B.beforeCompanion) : Nonempty (Shell B J.code) := by
  have base : B.beforeCompanion<+:T.chart.older := by
    rw [T.stamp.shape,B.shape]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  cases w with
  | zero =>
    have early : B.t+2<T.chart.u := by have hp := B.old_cut; have p := B.head_gap; omega
    have addr : B.beforeCompanion.length=T.chart.v := by have := B.atV; omega
    exact ⟨⟨_,_,_,_,B.shape,List.prefix_rfl,addr,stable0,T.chart.head_order,early,
      first_trim T.stamp.firstHistory base addr.ge⟩⟩
  | succ q =>
    obtain ⟨m,⟨P,j,steps,last⟩⟩ := J
    obtain ⟨S,shape⟩ := terminal_cert last
    have res := path_keeps steps
    rw [S.retained] at res
    let L := pick T q m
    have keep : B.beforeCompanion<+:L.base.beforeCompanion :=
      (base.trans ((T.older_retained (q+1) (Chart.extra m)).trans L.earlier)).trans (List.prefix_append ..)
    exact ⟨⟨S.caller.prefixRows,S.caller.a,S.caller.c,S.caller.d,
      shape,keep.trans res,S.caller.addr,S.caller.stable,S.caller.order,S.caller.prior,S.caller.first⟩⟩

theorem dry_read {P : Pat} {s t p u v a c : ℕ}
    (st : s<t) (cut : t+1<p) (older : p<u) (uv : u<v)
    (S : (⟨v+1,[hook s t p u v]⟩ : Slice).Present P)
    (stable : Stable P) (size : P.length≠1) :
    Replay 1 (P++[hook u v (v+2) a c]) (P++[hook s t p a c]) := by
  let A : Slice := ⟨v+1,[hook s t p u v]⟩
  have named : ∀ r∈A.rows,∀ x∈r.1,
      x≤v+2 ∧ (x<u ∨ x=u ∨ x=v ∨ v+1≤x) := by
    intro r hr x hx
    obtain rfl := List.mem_singleton.mp hr
    simp only [hook,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  have cp := hook_copy P A u v (v+2) a c uv (by omega) rfl rfl S size named
  change copied (P++[hook u v (v+2) a c])=
    some (P++([hook s t p u v]).map (mapRow (rename u v a c))) at cp
  rw [List.map_singleton,map_hook st cut older uv] at cp
  have m := M_of_triv cp (by
    intro r hr fit
    rcases List.mem_append.mp hr with old|new
    · exact stable [_] r old fit
    · obtain rfl := List.mem_singleton.mp new
      simp [hook,suitable] at fit)
  exact .transient (case_of_copy size cp (by simp [hook]) (by simp [hook])) m (.done _)

theorem shell_dry_read {k : ℕ} {T : Tile k} {B : HeaderBase T} {P : Pat}
    (J : Shell B P) (dry : B.readStop=B.t+2) {s t p : ℕ}
    (st : s<t) (gap : t+1<p) (older : p<B.s)
    (old : (⟨B.t+1,[hook s t p B.s B.t]⟩ : Slice).Present B.beforeCompanion) :
    Replay 1 P (J.before++[hook s t p J.a J.c]) := by
  have base : base<+:J.before := by
    have h := T.baseBefore
    have e := B.shape
    have cap : B.beforeCompanion<+:T.stamp.atomPrefix := e.symm ▸ List.prefix_append ..
    have len : 2≤B.beforeCompanion.length := by have := B.atV; have := T.stamp.firstHistory.addresses; omega
    exact (WideCroppedHeadHistory.shorter_prefix h cap len).trans J.keep
  have size : J.before.length≠1 := by have h := base.length_le; change 2≤J.before.length at h; omega
  have mv := dry_read (a:=J.a) (c:=J.c) st gap older B.head_order (old.extend J.keep) J.stable size
  have shape : P=J.before++[hook B.s B.t (B.t+2) J.a J.c] := by simpa only [dry] using J.shape
  exact Eq.mp (congrArg (fun code=>Replay 1 code (J.before++[hook s t p J.a J.c])) shape.symm) mv

end LogicUnity.CrossRepo.WideHeaderDryRead
