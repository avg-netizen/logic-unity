import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaShadow
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal

theorem shadow_append {H P : Pat} (v : Valid P) (D : Pat) :
    shadow H (P++D)=shadow H P++D.map (tr (off H)) := by
  unfold shadow
  rw [List.drop_append_of_le_length (by have := v.base_len;omega),List.map_append,List.append_assoc]

theorem tr_cutLo {a i : ℕ} {t : Row×ℕ} (v : RowAt i t) :
    cutLo (tr a t)=a+cutLo t := by
  change fromEnd (t.1.map (a+·)) (t.2+2)=_
  exact fromEnd_map _ _ (by omega) v.step_fits

theorem tr_cutHi {a i : ℕ} {t : Row×ℕ} (v : RowAt i t) :
    cutHi (tr a t)=a+cutHi t := by
  change fromEnd (t.1.map (a+·)) (t.2+1)=_
  exact fromEnd_map _ _ (by omega) (by have := v.step_fits;omega)

theorem tr_head {a i : ℕ} {t : Row×ℕ} (v : RowAt i t) :
    (tr a t).1.headD 0=a+t.1.headD 0 := by
  obtain ⟨s,l⟩ := t
  cases s with
  | nil => have := v.nontrivial; simp at this
  | cons x xs => rfl

theorem idxOf_add (a x : ℕ) (s : Row) :
    (s.map (a+·)).idxOf (a+x)=s.idxOf x := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    by_cases eq : x=y
    · subst y;simp [List.idxOf_cons]
    · have e : a+x≠a+y := by omega
      have n : y≠x := Ne.symm eq
      have m : a+y≠a+x := Ne.symm e
      simp [List.idxOf_cons,n,m,ih]

theorem tr_entry {a i : ℕ} {t : Row×ℕ} (v : RowAt i t) (x : ℕ) :
    apEntry (tr a t).1 t.2 (a+x)=(apEntry t.1 t.2 x).map (a+·) := by
  let f : ℕ→ℕ := (a+·)
  have inc : StrictMono f := by intro x y h;dsimp [f];omega
  have mem : f x∈t.1.map f ↔ x∈t.1 := by simp [inc.injective.eq_iff]
  have sz := v.step_fits
  change apEntry (t.1.map f) t.2 (f x)=(apEntry t.1 t.2 x).map f
  unfold apEntry
  rw [fromEnd_map _ _ (by omega) (by omega : t.2+1≤t.1.length),
    show (t.1.map f).headD 0=f (t.1.headD 0) from tr_head v,
    fromEnd_map _ _ (by omega) sz,fromEnd_map _ _ (by omega) (by omega : 2≤t.1.length)]
  simp only [inc.lt_iff_lt,mem,show (t.1.map f).idxOf (f x)=t.1.idxOf x from idxOf_add a x t.1]
  split_ifs with hhi hhead hcut hx <;> try rfl
  · have h : x < cutLo t := hcut
    obtain ⟨_,fit⟩ := moved_low_bound v hx h
    rw [map_getD _ _ fit]
    rfl
  · have lo : cutLo t ≤ x := le_of_not_gt hcut
    change some (f (fromEnd t.1 2)+f x-f (cutLo t))=some (f (fromEnd t.1 2+x-cutLo t))
    congr 1
    dsimp [f]
    omega

theorem optMap_transport {α β α' β' : Type} (f : α → α') (g : β → β')
    (p : α → Option β) (q : α' → Option β') (s : List α)
    (h : ∀ x,q (f x)=(p x).map g) :
    optMap q (s.map f)=(optMap p s).map (List.map g) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [List.map_cons,optMap,h x,ih]
    cases p x <;> cases optMap p s <;> rfl

theorem tr_remap {a i : ℕ} {t : Row×ℕ} (v : RowAt i t) (pos : 0<cutLo t) (s : Row×ℕ) :
    remap (tr a t) (tr a s)=(remap t s).map (tr a) := by
  have fit := v.step_fits
  have p : 0<cutLo (tr a t) := by rw [tr_cutLo v];omega
  unfold remap ap
  change ((if (t.1.map (a+·)).length<t.2+2 ∨ cutLo (tr a t)=0 then none else
    optMap (apEntry (tr a t).1 t.2) (s.1.map (a+·))).map (fun q=>(q,s.2)))=_
  rw [if_neg (by simp;omega),if_neg (by change ¬(t.1.length<t.2+2 ∨ cutLo t=0);omega)]
  rw [optMap_transport (a+·) (a+·) _ _ _ (tr_entry v)]
  cases optMap (apEntry t.1 t.2) s.1 <;> rfl

theorem shadow_span {H P : Pat} {r : Row×ℕ} (v : Valid P)
    (rv : RowAt (P.length+1) r) (lo : 2≤cutLo r) :
    spanRows (shadow H P) (tr (off H) r)=(spanRows P r).map (tr (off H)) := by
  have hlen := host_len H
  have a : (host H).length=off H+1 := by unfold off;omega
  unfold spanRows
  rw [tr_cutLo rv,tr_cutHi rv,show off H+cutHi r-(off H+cutLo r)=cutHi r-cutLo r by omega]
  unfold shadow
  rw [List.drop_append,List.drop_of_length_le (by omega),List.nil_append,←List.map_drop,List.drop_drop]
  rw [show 1+(off H+cutLo r-1-(host H).length)=cutLo r-1 by omega,←List.map_take]

/-- Literal copying commutes with full address translation as soon
as its lower donor is row two or later. This includes copies crossing
any number of previous replicas, not only affine internal calls. -/
theorem shadow_copied {H P : Pat} {r : Row×ℕ} (h : Valid H)
    (vp : Valid P) (v : Valid (P++[r])) (lo : 2≤cutLo r) :
    copied (shadow H (P++[r]))=(copied (P++[r])).map (shadow H) := by
  have rv := rowAt_last v
  rw [shadow_snoc vp,copy_span v (by omega) vp.base_len]
  have vs := shadow_valid h v
  rw [shadow_snoc vp] at vs
  rw [copy_span vs (by rw [tr_cutLo rv];omega) (shadow_valid h vp).base_len,shadow_span vp rv lo]
  rw [optMap_transport (tr (off H)) (tr (off H)) _ _ _ (tr_remap rv (by omega))]
  cases e : optMap (remap r) (spanRows P r) with
  | none => rfl
  | some C => simp only [Option.map_some]; rw [shadow_append vp]

theorem shadow_M_of_stable {H P : Pat} {r : Row×ℕ} {Q : Pat} (h : Valid H) (sh : Stable H)
    (vp : Valid P) (v : Valid (P++[r])) (lo : 2≤cutLo r) (c : copied (P++[r])=some Q)
    (s : Stable Q) :
    M (shadow H (P++[r]))=some (shadow H Q) := by
  apply M_of_stable_copy
  · rw [shadow_copied h vp v lo,c];rfl
  · exact shadow_stable h sh (copied_valid v c) s

#print axioms shadow_copied
#print axioms shadow_M_of_stable
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
