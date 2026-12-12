import LogicUnity.CrossRepo.WidePackedWarmStep
import LogicUnity.CrossRepo.WideBareRibbon

/-! A recorded bare exit is the literal third ribbon,
with its persistent earlier parent band. -/
namespace LogicUnity.CrossRepo.WideBareExit

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareRibbon WideWarmRibbon WideWarmRun
open LogicUnity.CrossRepo.WidePackedChildStep WidePackedX WidePackedWord WideRenewedBottom
open LogicUnity.CrossRepo.WideNormalizationTrace WideHeadHistory

structure HeadExit (P : Pat) where
  earlier : Pat
  swept : Pat
  u : ℕ
  v : ℕ
  parent : ℕ
  anchor : ℕ
  site : ℕ
  band : Band earlier u v parent
  retained : earlier<+:swept
  positive : 3<u
  order : u<v
  parentAbove : v+2<parent
  beforeAnchor : parent<anchor
  beforeSite : anchor<site
  atSite : swept.length+1=site
  stable : Stable swept
  depth : ℕ
  history : History swept u v depth
  shape : P=swept++evens [u,v,v+1] [v+2,parent] anchor site

def HeadExit.read {P : Pat} (H : HeadExit P) : Pat :=
  (H.swept++evens [H.u,H.v,H.v+1] [H.v+2] H.anchor H.site)++
    H.band.rows.map (mapRow (ribbonMap H.u H.v H.parent H.anchor H.site))

theorem HeadExit.replay {P : Pat} (H : HeadExit P) : Replay 1 P H.read := by
  have r := older_ribbon_replay H.band H.retained H.positive H.order H.parentAbove
    H.beforeAnchor H.beforeSite H.atSite H.stable
  exact Eq.mp (congrArg (fun Q=>Replay 1 Q H.read) H.shape.symm) r

theorem HeadExit.rank_iff {P : Pat} (H : HeadExit P) {α : Ordinal.{0}} :
    HasRankRaw P α ↔ HasRankRaw H.read α := H.replay.rank_iff

def from_warm {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} (S : Opened V)
    {C : HeadSite k} (T : Returned C) (B : Band S.older V.u V.v S.owner)
    (hu : C.u=V.u) (hv : C.v=V.v) (hp : C.parent=S.owner)
    (pre : S.older<+:T.swept) : HeadExit T.window.older where
  earlier := S.older
  swept := T.swept
  u := C.u
  v := C.v
  parent := C.parent
  anchor := T.newU
  site := T.newV
  band := by rw [hu,hv,hp]; exact B
  retained := pre
  positive := by rw [hu]; exact S.packed.history.addresses.1
  order := C.head_increases
  parentAbove := by rw [hv,hp]; exact S.packed.before
  beforeAnchor := T.aboveParent
  beforeSite := T.packing.history.addresses.2
  atSite := T.sweptAt
  stable := T.stableSwept
  depth := d
  history := by rw [hu,hv]; exact S.packed.history.extend pre
  shape := T.ribbon

end LogicUnity.CrossRepo.WideBareExit

#print axioms LogicUnity.CrossRepo.WideBareExit.HeadExit.rank_iff
#print axioms LogicUnity.CrossRepo.WideBareExit.from_warm
