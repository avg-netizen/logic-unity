import LogicUnity.CrossRepo.DotCrossRootCrossingCopyStable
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

def imageShiftAt (a i lo d y : ℕ) : ℕ := sh (i+d+a-lo) d (sh a d y)

theorem cutLo_lift_at {i a d : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    cutLo (mapRow (sh a d) r)=sh a d (cutLo r) := by
  change fromEnd (r.1.map (sh a d)) (r.2+2)=_
  exact fromEnd_map _ _ (by omega) v.step_fits

theorem cutHi_lift_at {i a d : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    cutHi (mapRow (sh a d) r)=sh a d (cutHi r) := by
  change fromEnd (r.1.map (sh a d)) (r.2+1)=_
  exact fromEnd_map _ _ (by omega) (by have :=v.step_fits;omega)

theorem head_lift_at {i a d : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    (mapRow (sh a d) r).1.headD 0=sh a d (r.1.headD 0) := by
  rw [head_getD,head_getD]
  exact map_getD _ _ (by have :=v.nontrivial;omega)

theorem row_shift_at {i a d : ℕ} {r : Row×ℕ} (u : RowAt i r) (hi : a ≤ i) :
    RowAt (i+d) (mapRow (sh a d) r) := RawTransientClosure.rowAt_shift u hi

theorem imageShiftAt_before {a i lo d y : ℕ} (low : lo < a) (h : y ≤ i) :
    imageShiftAt a i lo d y=sh a d y := by
  unfold imageShiftAt sh
  split_ifs <;> omega

/-- For every original **shifted suffix** donor entry, the new
copy image is the old image with the original seam shift followed
by the one extra image-seam shift. Failure is preserved as well. -/
theorem ap_entry_cross_at {a i d : ℕ} {t : Row×ℕ} (u : RowAt i t)
    (own : a ≤ i) (lo : 0 < cutLo t) (low : cutLo t < a) (x : ℕ) :
    apEntry (t.1.map (sh a d)) t.2 (sh a d x)=
      (apEntry t.1 t.2 x).map (imageShiftAt a i (cutLo t) d) := by
  let f := sh a d
  have inc : StrictMono f := shift_mono a d
  have mem : f x∈t.1.map f ↔ x∈t.1 := by simp [inc.injective.eq_iff]
  have head := head_lift_at (a:=a) (d:=d) u
  have sz := u.step_fits
  have hd : t.1.headD 0 ≤ cutLo t := head_le_cut u.increasing sz
  have fcut : f (cutLo t)=cutLo t := if_pos low
  change apEntry (t.1.map f) t.2 (f x)=(apEntry t.1 t.2 x).map (imageShiftAt a i (cutLo t) d)
  unfold apEntry
  rw [ending _ _ (by omega) (by omega),
    show (t.1.map f).headD 0=f (t.1.headD 0) from head,
    ending _ _ (by omega) sz,ending _ _ (by omega) (by omega)]
  simp only [inc.lt_iff_lt,mem,index_map _ inc.injective]
  split_ifs with hhi hhead hcut hx <;> try rfl
  · have p : x ≤ i := by omega
    rw [Option.map_some,imageShiftAt_before low p]
  · have h : x < cutLo t := hcut
    obtain ⟨p,fit⟩ := moved_low_bound u hx h
    rw [mapped _ _ fit,Option.map_some,imageShiftAt_before low p]
  · have hcut' : cutLo t ≤ x := le_of_not_gt hcut
    rw [u.own]
    change some (f i+f x-f (cutLo t))=some (imageShiftAt a i (cutLo t) d (i+x-cutLo t))
    -- The own-coordinate identity occurs in the two affine terms.
    congr 1
    unfold imageShiftAt f sh
    split_ifs <;> omega

/-- The base donors are not relocated in the input: even their
last next-address 3 stays fixed. Their images therefore shift
only once, with no second image-seam shift. -/
theorem ap_entry_left_cross_at {a i d : ℕ} {t : Row×ℕ} (u : RowAt i t)
    (own : a ≤ i) (lo : 0 < cutLo t) (low : cutLo t < a) (hi : a ≤ cutHi t)
    {x : ℕ} (hx : x ≤ a) :
    apEntry (t.1.map (sh a d)) t.2 x=(apEntry t.1 t.2 x).map (sh a d) := by
  by_cases h : x < a
  · have fx : sh a d x=x := if_pos h
    have e := ap_entry_cross_at (d:=d) u own lo low x
    rw [fx] at e
    rw [e]
    unfold apEntry
    split_ifs <;> try rfl
    · simp only [Option.map_some,imageShiftAt_before low (show x ≤ i by omega)]
    · have b := moved_low_bound u (show x∈t.1 by assumption) (show x < cutLo t by assumption)
      simp only [Option.map_some,imageShiftAt_before low b.1]
    · rw [u.own]
      change some (imageShiftAt a i (cutLo t) d (i+x-cutLo t))=some (sh a d (i+x-cutLo t))
      congr 1
      unfold imageShiftAt sh
      split_ifs <;> omega
  · have x3 : x=a := by omega
    subst x
    have hi' : a ≤ cutHi (mapRow (sh a d) t) := by rw [cutHi_lift_at u,sh,if_neg (by omega)];omega
    have lo' : cutLo (mapRow (sh a d) t)=cutLo t := by rw [cutLo_lift_at u,sh,if_pos low]
    have vt := row_shift_at (a:=a) (d:=d) u own
    have ed := entry_affine u.increasing u.step_fits (by omega : cutLo t ≤ a) hi
    have ee := entry_affine vt.increasing vt.step_fits (show cutLo (mapRow (sh a d) t) ≤ a by rw [lo'];omega) hi'
    rw [vt.own,show fromEnd (mapRow (sh a d) t).1 ((mapRow (sh a d) t).2+2)=cutLo t from lo'] at ee
    change apEntry (t.1.map (sh a d)) t.2 a=some (i+d+a-cutLo t) at ee
    rw [ed,ee,u.own,Option.map_some]
    change some (i+d+a-cutLo t)=some (sh a d (i+a-cutLo t))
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

theorem remap_suffix_cross_at {a i d : ℕ} {t : Row×ℕ} (u : RowAt i t)
    (own : a ≤ i) (lo : 0 < cutLo t) (low : cutLo t < a) (s : Row×ℕ) :
    remap (mapRow (sh a d) t) (mapRow (sh a d) s)=
      (remap t s).map (mapRow (imageShiftAt a i (cutLo t) d)) := by
  have fit := u.step_fits
  have c : cutLo (mapRow (sh a d) t)=cutLo t := by rw [cutLo_lift_at u,sh,if_pos low]
  unfold remap ap
  simp only [mapRow,List.length_map]
  rw [show fromEnd (t.1.map (sh a d)) (t.2+2)=cutLo t from c]
  rw [if_neg (by omega),if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);omega)]
  rw [optMap_map_transport (sh a d) (imageShiftAt a i (cutLo t) d) _ _ s.1
    (fun x _=>ap_entry_cross_at u own lo low x)]
  cases optMap (apEntry t.1 t.2) s.1 <;> rfl

theorem remap_left_cross_at {a i d : ℕ} {t : Row×ℕ} (u : RowAt i t)
    (own : a ≤ i) (lo : 0 < cutLo t) (low : cutLo t < a) (hi : a ≤ cutHi t)
    {s : Row×ℕ} (bs : ∀ x∈s.1,x ≤ a) :
    remap (mapRow (sh a d) t) s=(remap t s).map (mapRow (sh a d)) := by
  have fit := u.step_fits
  have c : cutLo (mapRow (sh a d) t)=cutLo t := by rw [cutLo_lift_at u,sh,if_pos low]
  unfold remap ap
  simp only [mapRow,List.length_map]
  rw [show fromEnd (t.1.map (sh a d)) (t.2+2)=cutLo t from c]
  rw [if_neg (by omega),if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);omega)]
  have q := optMap_map_transport id (sh a d) _ _ s.1
    (fun x m=>ap_entry_left_cross_at u own lo low hi (bs x m))
  simp only [List.map_id,id_eq] at q
  rw [q]
  cases optMap (apEntry t.1 t.2) s.1 <;> rfl


#print axioms ap_entry_cross_at
#print axioms ap_entry_left_cross_at
#print axioms remap_suffix_cross_at
#print axioms remap_left_cross_at
end LogicUnity.CrossRepo.DotCrossRootCrossingCopy
