import LogicUnity.CrossRepo.DotCrossRootCrossingCopyCases
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingCopy
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootJunkWord
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open scoped Ordinal

/-- The second insertion is at the image of the first nonbase
donor address. It affects only the copied image, not the old prefix. -/
def imageShift (i lo d y : ℕ) : ℕ := sh (i+d+3-lo) d (sh 3 d y)

theorem index_before_cut {i : ℕ} {t : Row×ℕ} (u : RowAt i t)
    {x : ℕ} (m : x∈t.1) (lo : x < cutLo t) :
    t.1.idxOf x < t.1.length-(t.2+2) := by
  have sz := u.step_fits
  have e := List.idxOf_lt_length_of_mem m
  unfold cutLo fromEnd at lo
  rw [List.getD_eq_getElem _ _ (by have :=u.step_pos;omega)] at lo
  by_contra! le
  rcases le.eq_or_lt with eq|lt
  · simp only [eq,List.getElem_idxOf] at lo;omega
  · have wd := List.pairwise_iff_getElem.mp u.increasing _ _ (by have :=u.step_pos;omega) e lt
    rw [List.getElem_idxOf] at wd
    omega

theorem moved_low_bound {i : ℕ} {t : Row×ℕ} (u : RowAt i t)
    {x : ℕ} (m : x∈t.1) (lo : x < cutLo t) :
    t.1.getD (t.1.idxOf x+t.2) 0 ≤ i ∧ t.1.idxOf x+t.2 < t.1.length := by
  have h := u.step_fits
  have e := index_before_cut u m lo
  have fit : t.1.idxOf x+t.2 < t.1.length := by omega
  have ib : t.1.length-2 < t.1.length := by omega
  have k : t.1.idxOf x+t.2 < t.1.length-2 := by omega
  have a := List.pairwise_iff_getElem.mp u.increasing _ _ fit ib k
  have b : t.1[t.1.length-2]=i := (List.getD_eq_getElem _ _ ib).symm.trans u.own
  rw [b] at a
  exact ⟨by rw [List.getD_eq_getElem _ _ fit];exact a.le,fit⟩

theorem imageShift_before {i lo d y : ℕ} (low : lo < 3) (h : y ≤ i) :
    imageShift i lo d y=sh 3 d y := by
  unfold imageShift sh
  split_ifs <;> omega

/-- For every original **shifted suffix** donor entry, the new
copy image is the old image with the original seam shift followed
by the one extra image-seam shift. Failure is preserved as well. -/
theorem ap_entry_cross {i d : ℕ} {t : Row×ℕ} (u : RowAt i t)
    (own : 3 ≤ i) (lo : 0 < cutLo t) (low : cutLo t < 3) (x : ℕ) :
    apEntry (t.1.map (sh 3 d)) t.2 (sh 3 d x)=
      (apEntry t.1 t.2 x).map (imageShift i (cutLo t) d) := by
  let f := sh 3 d
  have inc : StrictMono f := shift_mono 3 d
  have mem : f x∈t.1.map f ↔ x∈t.1 := by simp [inc.injective.eq_iff]
  have head := head_lift (d:=d) u
  have sz := u.step_fits
  have hd : t.1.headD 0 ≤ cutLo t := head_le_cut u.increasing sz
  have fcut : f (cutLo t)=cutLo t := if_pos low
  change apEntry (t.1.map f) t.2 (f x)=(apEntry t.1 t.2 x).map (imageShift i (cutLo t) d)
  unfold apEntry
  rw [ending _ _ (by omega) (by omega),
    show (t.1.map f).headD 0=f (t.1.headD 0) from head,
    ending _ _ (by omega) sz,ending _ _ (by omega) (by omega)]
  simp only [inc.lt_iff_lt,mem,index_map _ inc.injective]
  split_ifs with hhi hhead hcut hx <;> try rfl
  · have p : x ≤ i := by omega
    rw [Option.map_some,imageShift_before low p]
  · have h : x < cutLo t := hcut
    obtain ⟨p,fit⟩ := moved_low_bound u hx h
    rw [mapped _ _ fit,Option.map_some,imageShift_before low p]
  · have hcut' : cutLo t ≤ x := le_of_not_gt hcut
    rw [u.own]
    change some (f i+f x-f (cutLo t))=some (imageShift i (cutLo t) d (i+x-cutLo t))
    -- The own-coordinate identity occurs in the two affine terms.
    congr 1
    unfold imageShift f sh
    split_ifs <;> omega

/-- The base donors are not relocated in the input: even their
last next-address 3 stays fixed. Their images therefore shift
only once, with no second image-seam shift. -/
theorem ap_entry_base_cross {i d : ℕ} {t : Row×ℕ} (u : RowAt i t)
    (own : 3 ≤ i) (lo : 0 < cutLo t) (low : cutLo t < 3) (hi : 3 ≤ cutHi t)
    {x : ℕ} (hx : x ≤ 3) :
    apEntry (t.1.map (sh 3 d)) t.2 x=(apEntry t.1 t.2 x).map (sh 3 d) := by
  by_cases h : x < 3
  · have fx : sh 3 d x=x := if_pos h
    have e := ap_entry_cross (d:=d) u own lo low x
    rw [fx] at e
    rw [e]
    unfold apEntry
    split_ifs <;> try rfl
    · simp only [Option.map_some,imageShift_before low (show x ≤ i by omega)]
    · have b := moved_low_bound u (show x∈t.1 by assumption) (show x < cutLo t by assumption)
      simp only [Option.map_some,imageShift_before low b.1]
    · rw [u.own]
      change some (imageShift i (cutLo t) d (i+x-cutLo t))=some (sh 3 d (i+x-cutLo t))
      congr 1
      unfold imageShift sh
      split_ifs <;> omega
  · have x3 : x=3 := by omega
    subst x
    have hi' : 3 ≤ cutHi (mapRow (sh 3 d) t) := by rw [cutHi_lift u,sh,if_neg (by omega)];omega
    have lo' : cutLo (mapRow (sh 3 d) t)=cutLo t := by rw [cutLo_lift u,sh,if_pos low]
    have vt := row_shift (d:=d) u own
    have ed := entry_affine u.increasing u.step_fits (by omega : cutLo t ≤ 3) hi
    have ee := entry_affine vt.increasing vt.step_fits (show cutLo (mapRow (sh 3 d) t) ≤ 3 by rw [lo'];omega) hi'
    rw [vt.own,show fromEnd (mapRow (sh 3 d) t).1 ((mapRow (sh 3 d) t).2+2)=cutLo t from lo'] at ee
    change apEntry (t.1.map (sh 3 d)) t.2 3=some (i+d+3-cutLo t) at ee
    rw [ed,ee,u.own,Option.map_some]
    change some (i+d+3-cutLo t)=some (sh 3 d (i+3-cutLo t))
    rw [sh,if_neg (by omega)]
    congr 1
    omega

private theorem optMap_map_transport {α β α' β' : Type} (f : α → α') (g : β → β')
    (p : α → Option β) (q : α' → Option β') (s : List α)
    (h : ∀ x∈s,q (f x)=(p x).map g) :
    optMap q (s.map f)=(optMap p s).map (List.map g) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have e := h x (by simp)
    have t := ih (fun y m=>h y (by simp [m]))
    simp only [List.map_cons,optMap,e,t]
    cases p x <;> cases optMap p s <;> rfl

theorem remap_suffix_cross {i d : ℕ} {t : Row×ℕ} (u : RowAt i t)
    (own : 3 ≤ i) (lo : 0 < cutLo t) (low : cutLo t < 3) (s : Row×ℕ) :
    remap (mapRow (sh 3 d) t) (mapRow (sh 3 d) s)=
      (remap t s).map (mapRow (imageShift i (cutLo t) d)) := by
  have fit := u.step_fits
  have c : cutLo (mapRow (sh 3 d) t)=cutLo t := by rw [cutLo_lift u,sh,if_pos low]
  unfold remap ap
  simp only [mapRow,List.length_map]
  rw [show fromEnd (t.1.map (sh 3 d)) (t.2+2)=cutLo t from c]
  rw [if_neg (by omega),if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);omega)]
  rw [optMap_map_transport (sh 3 d) (imageShift i (cutLo t) d) _ _ s.1
    (fun x _=>ap_entry_cross u own lo low x)]
  cases optMap (apEntry t.1 t.2) s.1 <;> rfl

theorem remap_base_cross {i d : ℕ} {t : Row×ℕ} (u : RowAt i t)
    (own : 3 ≤ i) (lo : 0 < cutLo t) (low : cutLo t < 3) (hi : 3 ≤ cutHi t)
    {s : Row×ℕ} (bs : ∀ x∈s.1,x ≤ 3) :
    remap (mapRow (sh 3 d) t) s=(remap t s).map (mapRow (sh 3 d)) := by
  have fit := u.step_fits
  have c : cutLo (mapRow (sh 3 d) t)=cutLo t := by rw [cutLo_lift u,sh,if_pos low]
  unfold remap ap
  simp only [mapRow,List.length_map]
  rw [show fromEnd (t.1.map (sh 3 d)) (t.2+2)=cutLo t from c]
  rw [if_neg (by omega),if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);omega)]
  have q := optMap_map_transport id (sh 3 d) _ _ s.1
    (fun x m=>ap_entry_base_cross u own lo low hi (bs x m))
  simp only [List.map_id,id_eq] at q
  rw [q]
  cases optMap (apEntry t.1 t.2) s.1 <;> rfl

#print axioms ap_entry_cross
#print axioms ap_entry_base_cross
#print axioms remap_suffix_cross
#print axioms remap_base_cross
end LogicUnity.CrossRepo.DotCrossRootCrossingCopy
