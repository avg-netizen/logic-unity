import LogicUnity.CrossRepo.WideRibbonSeedLink
import LogicUnity.CrossRepo.WidePackedWord

/-! A seed rollover may read a head older than the one
named in the last even pair. Its copied packed word
must use the actual target history, not an invented
direct predecessor pair. -/
namespace LogicUnity.CrossRepo.WideLinkedPacked

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideRibbonPrefix
open LogicUnity.CrossRepo.WideRibbonSeedLink WideWarmReread WideWarmRibbon WideArchiveMap
open LogicUnity.CrossRepo.WidePackedWord WideHeadHistory WideCompletionWord WideHeadCompletion
open LogicUnity.CrossRepo.WideCleanupPair

theorem target_history {P : Pat} {H : HeadExit P} :
    History (HeadExit.fixedPrefix H) H.anchor H.site (H.depth+1) := by
  have earlier : H.swept<+:HeadExit.fixedPrefix H := List.prefix_append ..
  exact .shifted (H.history.extend earlier) (H.parentAbove.trans H.beforeAnchor) H.beforeSite (pair_present H)

def shiftedCut {P : Pat} {H : HeadExit P} (L : SeedLink H) (q : ℕ) : ℕ :=
  H.site+2+(q-(L.v+2))

def linkPrefix {P U : Pat} {H : HeadExit P} (L : SeedLink H) {q : ℕ} (B : Band U L.u L.v q) : Pat :=
  HeadExit.fixedPrefix H++B.rows.map (mapRow (ribbonMap L.u L.v L.parent H.anchor H.site))

theorem link_at {P U : Pat} {H : HeadExit P} (L : SeedLink H) {q : ℕ} (B : Band U L.u L.v q) :
    (linkPrefix L B).length+1=shiftedCut L q := by
  have fix := fixed_at H
  have band := B.endAt
  simp only [linkPrefix,shiftedCut,List.length_append,List.length_map]
  omega

theorem map_agrees {P U : Pat} {H : HeadExit P} (L : SeedLink H) {q : ℕ} (B : Band U L.u L.v q)
    (lo : L.v+2<q) (hi : q<H.anchor) :
    B.rows.map (mapRow (ribbonMap L.u L.v L.parent H.anchor H.site))=
      B.rows.map (mapRow (ribbonMap L.u L.v q H.anchor H.site)) := by
  have parent : L.parent<H.anchor := L.earlier.trans (by
    have := H.order; have := H.parentAbove; have := H.beforeAnchor; omega)
  apply List.map_congr_left
  intro r hr
  change (r.1.map _,r.2)=(r.1.map _,r.2)
  congr 1
  apply List.map_congr_left
  intro x hx
  exact ribbon_agree L.order L.pAbove lo parent hi H.beforeSite (B.entries r hr x hx).1

def linkBand {P U : Pat} {H : HeadExit P} (L : SeedLink H) {q : ℕ} (B : Band U L.u L.v q)
    (lo : L.v+2<q) (hi : q<H.anchor) :
    Band (linkPrefix L B) H.anchor H.site (shiftedCut L q) := by
  unfold linkPrefix
  rw [map_agrees L B lo hi]
  exact Band.relocated B L.pos L.order lo hi H.beforeSite (fixed_at H)

theorem link_stable {P U : Pat} {H : HeadExit P} (L : SeedLink H) {q : ℕ} (B : Band U L.u L.v q)
    (lo : L.v+2<q) (hi : q<H.anchor) : Stable (linkPrefix L B) := by
  unfold linkPrefix
  rw [map_agrees L B lo hi]
  exact stable_append_local
    (stable_even_suffix H.stable (evens_unsuitable [H.u,H.v,H.v+1] [H.v+2] H.anchor H.site rfl))
    (B.local_map L.pos L.order lo hi H.beforeSite (fixed_at H))

structure LastPacked {P : Pat} {H : HeadExit P} (L : SeedLink H) (k d : ℕ) where
  earlier : Pat
  window : Pat
  owner : ℕ
  band : Band earlier L.u L.v owner
  before : owner<L.parent
  baseIn : base<+:earlier
  packing : Packed earlier window L.u L.v owner k d
  split : L.source=earlier++window

structure OpenPacket {P : Pat} {H : HeadExit P} {L : SeedLink H} {k d : ℕ} (T : LastPacked L k d) where
  earlier : Pat
  window : Pat
  owner : ℕ
  atOwner : earlier.length+1=owner
  baseIn : base<+:earlier
  stable : Stable earlier
  band : Band earlier H.anchor H.site owner
  packing : Packed earlier window H.anchor H.site owner k (H.depth+1)
  word : packing.word=T.packing.word
  shape : L.reread=earlier++window

def wake {P : Pat} {H : HeadExit P} {L : SeedLink H} {k d : ℕ}
    (T : LastPacked L k d) : OpenPacket T := by
  let R := linkPrefix L T.band
  let f := ribbonMap L.u L.v L.parent H.anchor H.site
  let q := shiftedCut L T.owner
  have lo := T.packing.before
  have scale : L.parent<H.anchor := L.earlier.trans (by
    have := H.order; have := H.parentAbove; have := H.beforeAnchor; omega)
  have hi : T.owner<H.anchor := T.before.trans scale
  have gap : H.site+2<q := by dsimp [q,shiftedCut]; omega
  have stepHead : L.u<H.anchor := by have := L.order; have := L.pAbove; omega
  have M : HeadMap f L.u L.v T.owner H.anchor H.site q :=
    ribbon_map L.order L.pAbove scale H.beforeSite lo.le
  have pre : T.earlier<+:R :=
    (show T.earlier<+:L.source from ⟨T.window,T.split.symm⟩).trans <|
      L.present.trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have history : History R H.anchor H.site (H.depth+1) :=
    (target_history (H:=H)).extend (List.prefix_append ..)
  let K := T.packing.remap pre M stepHead gap history
  refine ⟨R,_,q,link_at L T.band,T.baseIn.trans pre,link_stable L T.band lo hi,
    linkBand L T.band lo hi,K,rfl,?_⟩
  change HeadExit.fixedPrefix H++L.band.rows.map (mapRow f)=R++T.window.map (mapRow f)
  rw [compare_bands L.band T.band T.split,List.map_append,←List.append_assoc]
  rfl

theorem OpenPacket.rank_iff {P : Pat} {H : HeadExit P} {L : SeedLink H} {k d : ℕ}
    {T : LastPacked L k d} (R : OpenPacket T) {α : Ordinal.{0}} :
    HasRankRaw P α ↔ HasRankRaw (R.earlier++R.window) α := by
  rw [←R.shape]
  exact L.rank_iff

end LogicUnity.CrossRepo.WideLinkedPacked

#print axioms LogicUnity.CrossRepo.WideLinkedPacked.target_history
#print axioms LogicUnity.CrossRepo.WideLinkedPacked.OpenPacket.rank_iff
