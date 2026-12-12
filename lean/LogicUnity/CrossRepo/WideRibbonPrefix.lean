import LogicUnity.CrossRepo.WideWarmReread

/-! Clipping a named ribbon at any earlier valid boundary
commutes with mapping it. This is independent of the
shape of the last archived packet. -/
namespace LogicUnity.CrossRepo.WideRibbonPrefix

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideWarmReread
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideWarmPair WideHeadCompletion
open LogicUnity.CrossRepo.WideHeadHistory WideCompletionWord WideArchiveMap WidePackedWord
open LogicUnity.CrossRepo.WideCleanupPair

def copyBand {P U : Pat} (H : HeadExit P) {q : ℕ} (B : Band U H.u H.v q) : Pat :=
  HeadExit.fixedPrefix H++B.rows.map (mapRow (ribbonMap H.u H.v H.parent H.anchor H.site))

def translatedOwner {P : Pat} (H : HeadExit P) (q : ℕ) : ℕ :=
  H.site+2+(q-(H.v+2))

theorem fixed_at {P : Pat} (H : HeadExit P) : (HeadExit.fixedPrefix H).length+1=H.site+2 := by
  have n := H.atSite
  simp [HeadExit.fixedPrefix,evens_length]
  omega

theorem pair_present {P : Pat} (H : HeadExit P) :
    (⟨H.site,[firstRow H.u H.v H.anchor H.site,lastRow H.u H.v H.anchor H.site]⟩ :
      WideArchive.Slice).Present (HeadExit.fixedPrefix H) :=
  ⟨H.swept,[],H.atSite,by simp [HeadExit.fixedPrefix,bottom_shape]⟩

theorem prefix_copy_at {P U : Pat} (H : HeadExit P) {q : ℕ} (B : Band U H.u H.v q) :
    (copyBand H B).length+1=translatedOwner H q := by
  have n := fixed_at H
  have m := B.endAt
  simp only [copyBand,List.length_append,List.length_map,translatedOwner]
  omega

def copy_cert {P U : Pat} (H : HeadExit P) {q : ℕ} (B : Band U H.u H.v q)
    (lo : H.v+2<q) (hi : q<H.anchor) :
    Band (copyBand H B) H.anchor H.site (translatedOwner H q) := by
  have same : B.rows.map (mapRow (ribbonMap H.u H.v H.parent H.anchor H.site))=
      B.rows.map (mapRow (ribbonMap H.u H.v q H.anchor H.site)) := by
    apply List.map_congr_left
    intro r hr
    change (r.1.map _,r.2)=(r.1.map _,r.2)
    congr 1
    apply List.map_congr_left
    intro x hx
    exact ribbon_agree H.order H.parentAbove lo H.beforeAnchor hi H.beforeSite (B.entries r hr x hx).1
  unfold copyBand
  rw [same]
  exact Band.relocated B H.positive H.order lo hi H.beforeSite (fixed_at H)

theorem copy_stable {P U : Pat} (H : HeadExit P) {q : ℕ} (B : Band U H.u H.v q)
    (lo : H.v+2<q) (hi : q<H.anchor) : Stable (copyBand H B) := by
  let f := ribbonMap H.u H.v H.parent H.anchor H.site
  have same : B.rows.map (mapRow f)=B.rows.map
      (mapRow (ribbonMap H.u H.v q H.anchor H.site)) := by
    apply List.map_congr_left
    intro r hr
    change (r.1.map _,r.2)=(r.1.map _,r.2)
    congr 1
    apply List.map_congr_left
    intro x hx
    exact ribbon_agree H.order H.parentAbove lo H.beforeAnchor hi H.beforeSite (B.entries r hr x hx).1
  unfold copyBand
  change Stable (HeadExit.fixedPrefix H++B.rows.map (mapRow f))
  rw [same]
  exact stable_append_local
    (stable_even_suffix H.stable (evens_unsuitable [H.u,H.v,H.v+1] [H.v+2] H.anchor H.site rfl))
    (B.local_map H.positive H.order lo hi H.beforeSite (fixed_at H))

theorem prefix_retained {P U : Pat} (H : HeadExit P) {q : ℕ} (B : Band U H.u H.v q)
    (pre : U<+:H.swept) : U<+:copyBand H B :=
  pre.trans ((List.prefix_append ..).trans (List.prefix_append ..))

def copyPacked {P U W : Pat} (H : HeadExit P) {q k d : ℕ} (B : Band U H.u H.v q)
    (pre : U<+:H.swept) (K : Packed U W H.u H.v q k d) :
    Packed (copyBand H B) (W.map (mapRow (ribbonMap H.u H.v H.parent H.anchor H.site)))
      H.anchor H.site (translatedOwner H q) k (d+1) := by
  have lo := K.before
  have gap := H.parentAbove.trans H.beforeAnchor
  have next : H.site+2<translatedOwner H q := by unfold translatedOwner; omega
  exact K.rehead (prefix_retained H B pre)
    (ribbon_map H.order H.parentAbove H.beforeAnchor H.beforeSite lo.le)
    gap H.beforeSite next ((pair_present H).extend (List.prefix_append ..))

theorem copy_split {P U V W : Pat} (H : HeadExit P) {q j : ℕ}
    (B : Band U H.u H.v q) (C : Band V H.u H.v j) (cut : U=V++W) :
    copyBand H B=copyBand H C++W.map (mapRow (ribbonMap H.u H.v H.parent H.anchor H.site)) := by
  unfold copyBand
  rw [compare_bands B C cut,List.map_append,List.append_assoc]

end LogicUnity.CrossRepo.WideRibbonPrefix

#print axioms LogicUnity.CrossRepo.WideRibbonPrefix.copy_cert
#print axioms LogicUnity.CrossRepo.WideRibbonPrefix.copyPacked
#print axioms LogicUnity.CrossRepo.WideRibbonPrefix.copy_split
