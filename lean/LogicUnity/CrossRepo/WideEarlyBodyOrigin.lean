import LogicUnity.CrossRepo.WideWarmSweepSource
import LogicUnity.CrossRepo.WideHeaderTileView

/-! A zero-word source remembers the earlier header tile
and the actual frozen copy index, not just an early cut
with matching dimensions. -/
namespace LogicUnity.CrossRepo.WideEarlyBodyOrigin

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmTile WideHeaderTileView
open LogicUnity.CrossRepo.WideWarmRun WideWarmSweep WideWarmSweepSource
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmEven WideWarmTall
open LogicUnity.CrossRepo.WideNormalizationTrace

inductive EarlySource (P : Pat) (a : ℕ) : Prop
  | initial (T : Tile 0) (B : HeaderBase T) (n : ℕ) :
      P=(T.chart.copy n).site.cut→a=(T.chart.copy n).site.start→EarlySource P a
  | archived (T : Tile 0) (B : HeaderBase T) (q t n : ℕ) :
      P=((T.atCopy q t).chart.copy n).site.cut→
      a=((T.atCopy q t).chart.copy n).site.start→EarlySource P a

/-- The raw warm index chooses a genuinely earlier tile in the zero case. -/
def IndexedSource (r : ℕ) (P : Pat) (a : ℕ) : Prop :=
  BodySource P a ∧ (r=0→EarlySource P a)

theorem linked_sweep {r : ℕ} (C : Chart (2*r)) :
    ∃ e P a c, (e=false → a=C.owner+1) ∧ (e=true → C.owner+1<a) ∧
      Stable P ∧ P.length+1=c ∧ a<c ∧ C.site.preRows<+:P ∧
      Replay (7*r+1) (C.older++C.window) (bottom C.site e P a c) ∧
      BodySource P a ∧ (r=0→P=C.site.cut ∧ a=C.site.start) := by
  cases r with
  | zero =>
    let S := C.site
    obtain ⟨st,len,lt⟩ := last_cut_ready S
    have p : S.preRows<+:S.cut := (List.prefix_append ..).trans (List.prefix_append ..)
    have path := HeadSite.run 0 S
    change Replay 1 S.pattern (S.final 0) at path
    have eq : S.final 0=bottom S false S.cut S.start S.endY := by
      simp [HeadSite.final,bottom,bottomSpine,ribbonHead,last_tall,parityPad,List.append_assoc]
    change Replay 1 C.site.pattern _ at path
    rw [C.site_pattern,eq] at path
    exact ⟨false,S.cut,S.start,S.endY,fun _=>rfl,by simp,st,len,lt,p,path,.early S rfl rfl,fun _=>⟨rfl,rfl⟩⟩
  | succ r =>
    obtain ⟨e,P,a,c,early,late,st,len,ac,keep,run,src⟩ := sweep_source C
    exact ⟨e,P,a,c,early,late,st,len,ac,keep,run,src,fun h=>(Nat.succ_ne_zero r h).elim⟩

theorem linked_open {r : ℕ} (C : Chart (2*r)) (m : ℕ) :
    let S := C.copy (Chart.extra m)
    ∃ B e P a c, E C.pattern (m+1)=some B ∧
      (e=false → a=S.owner+1) ∧ (e=true → S.owner+1<a) ∧
      Stable P ∧ P.length+1=c ∧ a<c ∧ S.site.preRows<+:P ∧
      Replay (7*r+1) B (bottom S.site e P a c) ∧
      BodySource P a ∧ (r=0→P=S.site.cut ∧ a=S.site.start) := by
  let S := C.copy (Chart.extra m)
  obtain ⟨e,P,a,c,early,late,st,len,ac,keep,run,src,zero⟩ := linked_sweep S
  exact ⟨S.older++S.window,e,P,a,c,C.opens m,early,late,st,len,ac,keep,run,src,zero⟩

end LogicUnity.CrossRepo.WideEarlyBodyOrigin
