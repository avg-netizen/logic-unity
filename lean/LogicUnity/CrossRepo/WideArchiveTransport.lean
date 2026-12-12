import LogicUnity.CrossRepo.WideWarmArchiveRun

/-! Mapping a head read preserves the complete positional
archive, including its older X reader and first collar. -/
namespace LogicUnity.CrossRepo.WideArchiveTransport

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideWarmReread WideRibbonPrefix
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideHeadCompletion
open LogicUnity.CrossRepo.WideLastWarmClone WideLastXArchive WideWarmArchiveRun
open LogicUnity.CrossRepo.WideRereadCollar WideXDrain WideBandOrigin

def smallerHead {P U : Pat} (H : HeadExit P) {p : ℕ} (B : Band U H.u H.v p)
    (pre : U<+:H.swept) (low : H.v+2<p) (hi : p<H.anchor) :
    HeadExit (H.swept++evens [H.u,H.v,H.v+1] [H.v+2,p] H.anchor H.site) where
  earlier := U
  swept := H.swept
  u := H.u
  v := H.v
  parent := p
  anchor := H.anchor
  site := H.site
  band := B
  retained := pre
  positive := H.positive
  order := H.order
  parentAbove := low
  beforeAnchor := hi
  beforeSite := H.beforeSite
  atSite := H.atSite
  stable := H.stable
  depth := H.depth
  history := H.history
  shape := rfl

theorem smaller_eq_copy {P U : Pat} (H : HeadExit P) {p : ℕ} (B : Band U H.u H.v p)
    (pre : U<+:H.swept) (low : H.v+2<p) (hi : p<H.anchor) :
    (smallerHead H B pre low hi).read=copyBand H B := by
  change HeadExit.fixedPrefix H++B.rows.map (mapRow (ribbonMap H.u H.v p H.anchor H.site))=
    HeadExit.fixedPrefix H++B.rows.map (mapRow (ribbonMap H.u H.v H.parent H.anchor H.site))
  congr 1
  apply List.map_congr_left
  intro r hr
  change (r.1.map _,r.2)=(r.1.map _,r.2)
  congr 1
  apply List.map_congr_left
  intro x hx
  exact ribbon_agree H.order low H.parentAbove hi H.beforeAnchor H.beforeSite (B.entries r hr x hx).1

def copyWarm {P U : Pat} (H : HeadExit P) {p k d : ℕ} (B : Band U H.u H.v p)
    (pre : U<+:H.swept) (hi : p<H.anchor) (T : WarmTail U H.u H.v p k d) :
    WarmTail (copyBand H B) H.anchor H.site (translatedOwner H p) k (d+1) := by
  let R := copyBand H T.band
  have pre' : T.prefixRows<+:H.swept := (show T.prefixRows<+:U from ⟨T.window,T.split.symm⟩).trans pre
  have old := T.packing.before
  have top := T.before.trans hi
  let K := copyPacked H T.band pre' T.packing
  have less : translatedOwner H T.owner<translatedOwner H p := by
    have h : T.owner<p := T.before
    unfold translatedOwner
    omega
  exact ⟨R,_,_,prefix_copy_at H T.band,T.baseIn.trans (prefix_retained H T.band pre'),less,
    copy_stable H T.band old top,copy_cert H T.band old top,K,T.single,copy_split H B T.band T.split⟩

theorem copyEndX {P U : Pat} (H : HeadExit P) {p k d : ℕ} (B : Band U H.u H.v p)
    (pre : U<+:H.swept) (hi : p<H.anchor) (A : EndX U H.u H.v p k d) :
    ∃ X : EndX (copyBand H B) H.anchor H.site (translatedOwner H p) k (d+1),
      X.packing.word=A.packing.word := by
  have low := A.packing.before.trans A.earlierOwner
  let F := smallerHead H B pre low hi
  let W := wake (H:=F) A.collar
  let G := setCount W.frame 1
  have old : A.t+1<H.anchor := A.olderReader.trans (by
    have := H.parentAbove
    have := H.beforeAnchor
    have := H.order
    omega)
  have q : W.frame.owner<translatedOwner H p := by
    have e := W.shorter
    have w : H.site+2+W.band.rows.length=W.frame.owner := W.band.endAt
    have b : H.v+2+B.rows.length=p := B.endAt
    change W.band.rows.length<B.rows.length at e
    unfold translatedOwner
    omega
  have shape : copyBand H B=G.older++G.band := by
    rw [←smaller_eq_copy H B pre low hi]
    simpa only [F,G,setCount,XFrame.prefixRows,XFrame.band,List.append_assoc] using W.shape
  exact ⟨⟨A.s,A.t,old,G,q,W.packing,W.band,shape⟩,W.first⟩

theorem copyRun {P : Pat} (H : HeadExit P) {k d : ℕ} :
    ∀ {U p n hasX} (B : Band U H.u H.v p) (pre : U<+:H.swept) (hi : p<H.anchor),
      WarmStack H.u H.v k d U p n hasX →
        Nonempty (WarmStack H.anchor H.site k (d+1) (copyBand H B) (translatedOwner H p) n hasX) := by
  intro U p n hasX B pre hi R
  induction R with
  | collar _ A single =>
    obtain ⟨X,e⟩ := copyEndX H B pre hi A
    exact ⟨.collar (copy_cert H B (A.packing.before.trans A.earlierOwner) hi) X (e.trans single)⟩
  | @seed U p D single =>
    have row : D.rows=B.rows := by simpa using (split_payload (W:=[]) B D (by simp)).2
    have lo : H.v+2<p := by have h := D.endAt; omega
    let copied := copy_cert H B lo hi
    have shape : copyBand H B=HeadExit.fixedPrefix H++B.rows.map
        (mapRow (ribbonMap H.u H.v H.parent H.anchor H.site)) := rfl
    have size := (payload_of_shape copied (fixed_at H) shape).2
    refine ⟨.seed copied ?_⟩
    rw [size,List.length_map,←row,single]
  | snoc T rest ih =>
    have pre' : T.prefixRows<+:H.swept := (show T.prefixRows<+:_ from ⟨T.window,T.split.symm⟩).trans pre
    obtain ⟨tail⟩ := ih T.band pre' (T.before.trans hi)
    exact ⟨.snoc (copyWarm H B pre hi T) tail⟩

end LogicUnity.CrossRepo.WideArchiveTransport

#print axioms LogicUnity.CrossRepo.WideArchiveTransport.copyEndX
#print axioms LogicUnity.CrossRepo.WideArchiveTransport.copyRun
