import LogicUnity.CrossRepo.WideNativeCompanionExit

/-! The header interpreter can start at ANY typed tile
and word count. A preexisting source witness is not needed:
the first positive opening constructs a new certified active
state, while zero returns to the exact companion directly. -/
namespace LogicUnity.CrossRepo.WideHeaderTileEntry

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmFan WideHeaderTileView
open LogicUnity.CrossRepo.WideHeaderLanding WideHeaderTicket WideHeaderMachine
open LogicUnity.CrossRepo.WideHeaderTicketMove WideHeaderRawPrimitive
open LogicUnity.CrossRepo.WideWarmSweepSource WideEarlyBodyOrigin
open LogicUnity.CrossRepo.WideWarmExit WideWarmRibbon WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideSeedNumeric (sigma_sup)
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves RawLiteralReach

noncomputable def launch {r : ℕ} (T : Tile (2*r)) (B : HeaderBase T) (q m : ℕ) :
    Active r (baseTag B) := by
  let L := pick T q m
  have p : L.prefixRows<+:L.base.beforeCompanion := List.prefix_append ..
  exact {
    tile := L.tile
    base := L.base
    book := .link T B q (Chart.extra m) .root
    kept := ⟨((T.older_retained (q+1) (Chart.extra m)).trans L.earlier).trans p,
      ((List.prefix_append ..).trans L.earlier).trans p,trivial⟩
    ready := stable_even_suffix L.ready (by simp [firstRow,X_head,suitable])
    origin := by
      change BodySource (L.prefixRows++[_]).dropLast L.a
      rw [List.dropLast_concat]
      exact L.origin
    early := by
      intro eq
      change EarlySource (L.prefixRows++[_]).dropLast L.a
      rw [List.dropLast_concat]
      exact L.early B eq
    words := q
    oldU := T.chart.u
    oldV := T.chart.v
    entryPrefix := T.chart.older
    entryKept := ((T.older_retained (q+1) (Chart.extra m)).trans L.earlier).trans p
    tileOrigin := by
      change TileOrigin r (L.prefixRows++[_]).dropLast L.a q T.chart.u T.chart.v (baseTag B) T.chart.older
      rw [List.dropLast_concat]
      exact .archived T B (Provenance.initial B) (Chart.extra m) L.site
    cold := by
      intro dry _
      have z : Chart.extra m=0 := dry.1
      unfold Chart.extra at z
      rw [pow_succ] at z
      have h := Nat.two_pow_pos m
      omega
    oldRow := by
      change L.prefixRows++[firstRow T.chart.u T.chart.v L.a L.c]=
        (L.prefixRows++[firstRow T.chart.u T.chart.v L.a L.c]).dropLast++[firstRow T.chart.u T.chart.v L.a L.c]
      rw [List.dropLast_concat]
  }

noncomputable def start {r : ℕ} (T : Tile (2*r)) (B : HeaderBase T) (q m : ℕ) :
    State r (baseTag B) := .active (launch T B q m)

def Callback {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) : ℕ→Type
  | 0 => PUnit
  | q+1 => Σ m : ℕ,Leaves (grammar r (baseTag B)) (start T B q m)

noncomputable def Callback.code {r w : ℕ} {T : Tile (2*r)} {B : HeaderBase T} :
    Callback B w→Pat := by
  cases w with
  | zero => exact fun _=>T.stamp.atomPrefix
  | succ q => exact fun j=>j.2.1

theorem Callback.reached {r w : ℕ} {T : Tile (2*r)} {B : HeaderBase T} (J : Callback B w) :
    Reaches (T.pattern w) J.code := by
  cases w with
  | zero => exact tile_zero_reaches T
  | succ q =>
    rcases J with ⟨m,⟨P,j,moves,last⟩⟩
    have tail := path_reaches (S:=start T B q m) moves
    obtain ⟨U,e⟩ := terminal_cert last
    have h : j.code=P := U.same.trans e.symm
    have base := ((Reaches.openAt (T.is_limit (q+1)) (pick T q m).open).trans
      (replay_reaches (pick T q m).replay))
    exact base.trans (h ▸ tail)

theorem tile_entry_numeric {r : ℕ} (T : Tile (2*r)) (B : HeaderBase T)
    (w : ℕ) {α : Ordinal.{0}} : HasRankRaw (T.pattern w) α ↔
      (∀ J : Callback B w,Ranked J.code) ∧ α=⨆ J : Callback B w,value J.code := by
  cases w with
  | zero =>
    rw [T.zero_rank]
    have eq : (⨆ J : Callback B 0,value J.code)=value T.stamp.atomPrefix := by
      apply le_antisymm
      · exact Ordinal.iSup_le (fun _=>le_rfl)
      · exact Ordinal.le_iSup _ (show Callback B 0 from PUnit.unit)
    rw [eq]
    exact ⟨fun h=>⟨fun _=>⟨α,h⟩,(value_eq h).symm⟩,fun ⟨h,e⟩=>
      e.symm ▸ value_rank (h (show Callback B 0 from PUnit.unit))⟩
  | succ q =>
    let A := Callback B (q+1)
    let f (x : A) : Ordinal.{0} := value x.code
    let g (m : ℕ) := ⨆ l : Leaves (grammar r (baseTag B)) (start T B q m),f ⟨m,l⟩
    have initial {β : Ordinal.{0}} : HasRankRaw (T.pattern (q+1)) β ↔
        ∃ b : ℕ→Ordinal.{0},(∀ m,HasRankRaw (start T B q m).code (b m)) ∧ β=⨆ m,b m :=
      limit_rank_iff_replay (T.is_limit (q+1)) (fun m=>(pick T q m).open) (fun m=>(pick T q m).replay)
    have flat : (⨆ m,g m)=(⨆ j : A,f j) := sigma_sup f
    constructor
    · intro h
      obtain ⟨v,hv,eq⟩ := initial.mp h
      have each (m : ℕ) : v m=g m := ((state_numeric (start T B q m)).mp (hv m)).2
      exact ⟨fun j=>((state_numeric (start T B q j.1)).mp (hv j.1)).1 j.2,
        eq.trans ((congrArg (fun a : ℕ→Ordinal.{0}=>⨆ m,a m) (funext each)).trans flat)⟩
    · rintro ⟨h,e⟩
      have ranks (m : ℕ) : HasRankRaw (start T B q m).code (g m) :=
        (state_numeric (start T B q m)).mpr ⟨fun l=>h ⟨m,l⟩,rfl⟩
      exact initial.mpr ⟨g,ranks,e.trans flat.symm⟩

end LogicUnity.CrossRepo.WideHeaderTileEntry

#print axioms LogicUnity.CrossRepo.WideHeaderTileEntry.tile_entry_numeric
