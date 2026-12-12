import LogicUnity.CrossRepo.WideWarmSweepSource
import LogicUnity.CrossRepo.WideHeaderBook

/-! A zero-word source remembers the earlier header tile
and the actual frozen copy index, not just an early cut
with matching dimensions. -/
namespace LogicUnity.CrossRepo.WideEarlyBodyOrigin

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmTile WideHeaderTileView
open LogicUnity.CrossRepo.WideWarmRun WideWarmSweep WideWarmSweepSource
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmEven WideWarmTall
open LogicUnity.CrossRepo.WideNormalizationTrace WideHeaderTicket WideWarmExit

inductive EarlySource (P : Pat) (a : ℕ) : Prop
  | initial (T : Tile 0) (B : HeaderBase T) (n : ℕ) :
      P=(T.chart.copy n).site.cut→a=(T.chart.copy n).site.start→EarlySource P a
  | archived (T : Tile 0) (B : HeaderBase T) (q t n : ℕ) :
      P=((T.atCopy q t).chart.copy n).site.cut→
      a=((T.atCopy q t).chart.copy n).site.start→EarlySource P a

/-- Retain the actual producer even after normalizing, reheading or copying a body. -/
inductive TileOrigin (r : ℕ) (P : Pat) (a : ℕ) : ℕ→ℕ→ℕ→Tag→Pat→Prop
  | initial (T : Tile (2*r)) (B : HeaderBase T) (n : ℕ) :
      0<n→SiteBody P a r (T.chart.copy n).site→TileOrigin r P a n T.chart.u T.chart.v (baseTag B) T.chart.older
  | archived (T : Tile (2*r)) (B : HeaderBase T) (prior : Provenance B) (t : ℕ) {w : ℕ} :
      SiteBody P a r ((T.atCopy (w+1) t).chart.copy w).site→TileOrigin r P a w T.chart.u T.chart.v prior.tag prior.entryPrefix

/-- The last birth before the root was an answer to a
one-word ticket with one live copy. Its remaining saved
copies are zero, and all older tickets have zero as well. -/
inductive ColdOrigin (r : ℕ) (P : Pat) (a : ℕ) : ℕ→ℕ→Tag→Pat→Prop
  | archived (T : Tile (2*r)) (B : HeaderBase T) (prior : Provenance B)
      (dry : prior.book.Dry) :
      SiteBody P a r ((T.atCopy 1 0).chart.copy 0).site→
      ColdOrigin r P a T.chart.u T.chart.v prior.tag prior.entryPrefix

theorem ColdOrigin.origin {r a s t : ℕ} {tag : Tag} {P imm : Pat}
    (C : ColdOrigin r P a s t tag imm) : TileOrigin r P a 0 s t tag imm := by
  cases C with
  | archived T B prior _ body => exact .archived T B prior 0 body

theorem TileOrigin.older {r w a s t : ℕ} {tag : Tag} {P anchor : Pat} (H : TileOrigin r P a w s t tag anchor) :
    tag.stop<s ∧ s<t := by
  cases H with
  | initial T B n _ _ => exact ⟨B.head_gap,T.chart.head_order⟩
  | archived T B old t _ => exact ⟨old.stop_before,T.chart.head_order⟩

/-- A native caller carries its nearest warm producer, the exact
first row, and a bound on the older native lead's last name. -/
structure IndexedSource (r : ℕ) (Q : Pat) (a c p : ℕ) : Prop where
  body : BodySource Q.dropLast a
  early : r=0→EarlySource Q.dropLast a
  tile : ∃ s t tag imm, TileOrigin r Q.dropLast a 0 s t tag imm ∧
    Q=Q.dropLast++[firstRow s t a c] ∧ p<tag.stop

theorem linked_sweep {r : ℕ} (C : Chart (2*r)) :
    ∃ e P a c, (e=false → a=C.owner+1) ∧ (e=true → C.owner+1<a) ∧
      Stable P ∧ P.length+1=c ∧ a<c ∧ C.site.preRows<+:P ∧
      Replay (7*r+1) (C.older++C.window) (bottom C.site e P a c) ∧
      BodySource P a ∧ (r=0→P=C.site.cut ∧ a=C.site.start) ∧ SiteBody P a r C.site := by
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,run,src⟩ := sweep_site C
  exact ⟨e,P,a,c,early,late,st,len,ac,keep,run,src.body,src.zero,src⟩

theorem linked_open {r : ℕ} (C : Chart (2*r)) (m : ℕ) :
    let S := C.copy (Chart.extra m)
    ∃ B e P a c, E C.pattern (m+1)=some B ∧
      (e=false → a=S.owner+1) ∧ (e=true → S.owner+1<a) ∧
      Stable P ∧ P.length+1=c ∧ a<c ∧ S.site.preRows<+:P ∧
      Replay (7*r+1) B (bottom S.site e P a c) ∧
      BodySource P a ∧ (r=0→P=S.site.cut ∧ a=S.site.start) ∧ SiteBody P a r S.site := by
  let S := C.copy (Chart.extra m)
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,run,src,zero,site⟩ := linked_sweep S
  exact ⟨S.older++S.window,e,P,a,c,C.opens m,early,late,st,len,ac,keep,run,src,zero,site⟩

end LogicUnity.CrossRepo.WideEarlyBodyOrigin
