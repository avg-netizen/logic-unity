import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCopy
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

theorem tr_nonNative {a i : ℕ} {t : Row×ℕ} (v : RowAt i t) (lo : 0<a) :
    (tr a t).1.take 3≠[0,1,2] := by
  intro e
  have f := congrArg (fun s : Row => s.headD 0) e
  have eq : ((tr a t).1.take 3).headD 0=(tr a t).1.headD 0 := by
    cases (tr a t).1 <;> rfl
  rw [eq,tr_head v] at f
  change a+t.1.headD 0=0 at f
  omega

theorem shadow_is_M {H P : Pat} {r : Row×ℕ} {Q : Pat} (h : Valid H) (v : Valid P)
    (vr : Valid (P++[r])) (c : copied (shadow H (P++[r]))=some Q) :
    Raw.case (shadow H (P++[r]))=.M := by
  rw [shadow_snoc v] at c ⊢
  apply copied_nonNative_M (shadow_valid h v).base_len _ c
  exact tr_nonNative (rowAt_last vr) (by unfold off;omega)

theorem singleton_span_leaf {U : Pat} {r : Row×ℕ} {b : ℕ}
    (lo : cutLo r=b) (hi : cutHi r=b+1)
    (fit : b-1<U.length) (row : U[b-1]=nodeRow 0 b) :
    spanRows U r=[nodeRow 0 b] := by
  unfold spanRows
  rw [lo,hi,show b+1-b=1 by omega]
  rw [List.drop_eq_getElem_cons fit]
  simp [row]

theorem single_leaf_remap {U : Pat} {r : Row×ℕ} {b : ℕ} (v : RowAt (U.length+1) r)
    (lo : cutLo r=b) (hi : cutHi r=b+1) (hh : 2<r.1.headD 0) :
    remap r (nodeRow 0 b)=some (nodeRow 0 (U.length+1)) := by
  have head := head_le_cut v.increasing v.step_fits
  change r.1.headD 0 ≤ cutLo r at head
  have b3 : 3≤b := by omega
  have e0 : apEntry r.1 r.2 0=some 0 := by
    unfold apEntry
    rw [show fromEnd r.1 (r.2+1)=b+1 from hi,if_neg (by omega),if_pos (by omega)]
  have e1 : apEntry r.1 r.2 1=some 1 := by
    unfold apEntry
    rw [show fromEnd r.1 (r.2+1)=b+1 from hi,if_neg (by omega),if_pos (by omega)]
  have e2 : apEntry r.1 r.2 2=some 2 := by
    unfold apEntry
    rw [show fromEnd r.1 (r.2+1)=b+1 from hi,if_neg (by omega),if_pos (by omega)]
  have e3 := entry_affine v.increasing v.step_fits (x:=b) (by change cutLo r≤b;omega) (by change b≤cutHi r;omega)
  have e4 := entry_affine v.increasing v.step_fits (x:=b+1) (by change cutLo r≤b+1;omega) (by change b+1≤cutHi r;omega)
  rw [v.own,show fromEnd r.1 (r.2+2)=b from lo,show U.length+1+b-b=U.length+1 by omega] at e3
  rw [v.own,show fromEnd r.1 (r.2+2)=b from lo,show U.length+1+(b+1)-b=U.length+1+1 by omega] at e4
  unfold remap ap
  rw [if_neg (by change ¬(r.1.length<r.2+2∨cutLo r=0);have :=v.step_fits;omega)]
  simp [nodeRow,optMap,e0,e1,e2,e3,e4]

theorem copy_to_leaf {U : Pat} {r : Row×ℕ} {b : ℕ}
    (v : Valid U) (vr : Valid (U++[r])) (lo : cutLo r=b) (hi : cutHi r=b+1)
    (head : 2<r.1.headD 0) (fit : b-1<U.length) (row : U[b-1]=nodeRow 0 b) :
    copied (U++[r])=some (leaf U) := by
  have rv := rowAt_last vr
  have hd := head_le_cut rv.increasing rv.step_fits
  change r.1.headD 0 ≤ cutLo r at hd
  rw [copy_span vr (by omega) v.base_len,singleton_span_leaf lo hi fit row]
  simp only [optMap,single_leaf_remap rv lo hi head,Option.map_some,leaf]

theorem shadow_anchor {H P : Pat} (v : Valid P) :
    ∃ fit : off H < (shadow H P).length,
      (shadow H P)[off H]=nodeRow 0 (off H+1) := by
  have len := shadow_len (H:=H) v
  have hh := host_len H
  have := v.base_len
  have f0 : off H < (shadow H P).length := by omega
  refine ⟨f0,?_⟩
  change (host H++(P.drop 1).map (tr (off H)))[off H]'f0=_
  have f : off H < (host H).length := by unfold off;omega
  rw [List.getElem_append_left f]
  unfold host leaf off
  rw [List.getElem_append_right (by simp),List.getElem_singleton]
  simp

theorem shadow_node_cuts {H : Pat} (p j : ℕ) :
    cutLo (tr (off H) (nodeRow p j))=off H+1 ∧
      cutHi (tr (off H) (nodeRow p j))=off H+2 ∧
      2 < (tr (off H) (nodeRow p j)).1.headD 0 ∨ H.length<2 := by
  by_cases h : 2≤H.length
  · left
    by_cases e : p=0 <;> simp [nodeRow,e,tr,mapRow,cutLo,cutHi,fromEnd,off] <;> omega
  · exact .inr (by omega)

theorem shadow_node_copy {H P : Pat} {p : ℕ} (h : Valid H) (v : Valid P)
    (vr : Valid (P++[nodeRow p (P.length+1)])) :
    copied (shadow H (P++[nodeRow p (P.length+1)]))=some (leaf (shadow H P)) := by
  have vs := shadow_valid h vr
  rw [shadow_snoc v] at vs ⊢
  obtain ⟨fit,row⟩ := shadow_anchor (H:=H) v
  have cuts := shadow_node_cuts (H:=H) p (P.length+1)
  have cs := cuts.resolve_right (by have :=h.base_len;omega)
  have fit' : off H+1-1<(shadow H P).length := by omega
  exact copy_to_leaf (shadow_valid h v) vs cs.1 cs.2.1 cs.2.2 fit' (by simpa only [Nat.add_sub_cancel] using row)

theorem shadow_node_M {H P : Pat} {p : ℕ} (h : Valid H) (sh : Stable H)
    (v : Valid P) (s : Stable P) (vr : Valid (P++[nodeRow p (P.length+1)])) :
    Raw.case (shadow H (P++[nodeRow p (P.length+1)]))=.M ∧
    M (shadow H (P++[nodeRow p (P.length+1)]))=some (leaf (shadow H P)) := by
  have c := shadow_node_copy h v vr
  exact ⟨shadow_is_M h v vr c,M_of_stable_copy c (leaf_stable (shadow_valid h v) (shadow_stable h sh v s))⟩

theorem shadow_base_eq (H : Pat) : shadow H base=host H++[([off H,off H+1,off H+2,off H+3],1)] := by
  rfl

theorem base_shadow_copy {H : Pat} (h : Valid H) :
    copied (shadow H base)=some (leaf (host H)) := by
  let r : Row×ℕ := ([off H,off H+1,off H+2,off H+3],1)
  have vs := shadow_valid h (valid_iff_syntax.mpr (by decide) : Valid base)
  rw [shadow_base_eq] at vs ⊢
  have hf := host_len H
  have fit : off H+1-1<(host H).length := by unfold off;omega
  have row : (host H)[off H+1-1]=nodeRow 0 (off H+1) := by
    unfold host leaf off
    simp only [Nat.add_sub_cancel]
    rw [List.getElem_append_right (by simp)]
    simp
  apply copy_to_leaf (leaf_valid (leaf_valid h)) vs (b:=off H+1)
  · rfl
  · rfl
  · change 2<off H
    have := h.base_len
    unfold off;omega
  · exact row

theorem base_shadow_M {H : Pat} (h : Valid H) (sh : Stable H) :
    Raw.case (shadow H base)=.M ∧ M (shadow H base)=some (leaf (host H)) := by
  have cv := base_shadow_copy h
  constructor
  · rw [shadow_base_eq] at cv ⊢
    apply copied_nonNative_M (leaf_valid (leaf_valid h)).base_len _ cv
    intro e
    have k := congrArg (fun xs : Row=>xs.headD 0) e
    change off H=0 at k
    unfold off at k;omega
  · exact M_of_stable_copy cv (leaf_stable (leaf_valid (leaf_valid h)) (leaf_stable (leaf_valid h) (leaf_stable h sh)))

#print axioms shadow_node_M
#print axioms base_shadow_M
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega

