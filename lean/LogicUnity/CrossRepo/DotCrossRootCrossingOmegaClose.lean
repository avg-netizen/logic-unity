import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaFlat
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
private abbrev O := Ordinal.{0}

/-- Two ordinary successor rows, followed by one suitable row
that copies the ENTIRE preceding tape from its second row onward.
It is literally the translated shadow with the two new anchors. -/
def closeRow (a : ℕ) : Row×ℕ := ([0,1,2,a,a+1,a+2,a+3],3)
def close (H : Pat) : Pat := host H++[closeRow (off H)]

theorem close_rowAt {a : ℕ} (lo : 3≤a) : RowAt (a+2) (closeRow a) := by
  refine ⟨?_,by simp [closeRow],rfl,rfl,by simp [closeRow,StepAllowed]⟩
  simp [closeRow,Increasing,List.pairwise_cons,show 0<a by omega,show 1<a by omega,show 2<a by omega,show 2≤a by omega,show 0<a+1 by omega,show 1<a+1 by omega,show 2<a+1 by omega,show 0<a+2 by omega,show 1<a+2 by omega,show 2<a+2 by omega,show 0<a+3 by omega,show 1<a+3 by omega,show 2<a+3 by omega]
  all_goals omega

theorem close_valid {H : Pat} (h : Valid H) : Valid (close H) := by
  apply valid_snoc (leaf_valid (leaf_valid h))
  rw [show (leaf (leaf H)).length+1=off H+2 by simp [leaf,off]]
  exact close_rowAt (by have :=h.base_len;unfold off;omega)

theorem close_stable {H : Pat} (h : Valid H) (s : Stable H) : Stable (close H) := by
  have hv : Valid (host H) := leaf_valid (leaf_valid h)
  have hs : Stable (host H) := leaf_stable (leaf_valid h) (leaf_stable h s)
  apply stable_from_predecessors (close_valid h)
  intro r m su
  rcases List.mem_append.mp m with old|new
  · have k := stable_predecessors hv hs old su
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem old
    have vv := hv.rows j hj
    rw [e] at vv
    have b := (gap_bounds vv su).2.1
    have hp : gapHi r-1<(host H).length := by omega
    unfold predecessor at *
    rw [List.getD_eq_getElem _ _ hp] at k
    rw [close,List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left hp]
    exact k
  · obtain rfl := List.mem_singleton.mp new
    change predecessor (close H) (off H)≤2
    unfold predecessor close host leaf off
    have len : H.length < ((H++[nodeRow 0 (H.length+1)])++[nodeRow 0 ((H++[nodeRow 0 (H.length+1)]).length+1)]++[closeRow (H.length+1)]).length := by simp
    simp only [Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_append_left (by simp),List.getElem_append_left (by simp),List.getElem_append_right (by omega)]
    simp [nodeRow,fromEnd]

theorem close_entry {a x : ℕ} (lo : 3≤a) (hi : x≤a) :
    apEntry (closeRow a).1 3 x=some (a+x) := by
  rcases x with _|_|x
  · simp [closeRow,apEntry,fromEnd,show ¬a<0 by omega]
  · simp [closeRow,apEntry,fromEnd,show ¬a<1 by omega]
  · change apEntry [0,1,2,a,a+1,a+2,a+3] 3 (x+1+1)=some (a+(x+1+1))
    have r := close_rowAt lo
    have l := entry_affine r.increasing r.step_fits (x:=x+1+1) (by change 2≤x+1+1;omega) (by change x+1+1≤a;omega)
    rw [r.own] at l
    change apEntry [0,1,2,a,a+1,a+2,a+3] 3 (x+1+1)=some (a+2+(x+1+1)-2) at l
    rw [l]
    congr 1
    omega

theorem close_remap {a : ℕ} {r : Row×ℕ} (lo : 3≤a) (bd : ∀ x∈r.1,x≤a) :
    remap (closeRow a) r=some (tr a r) := by
  unfold remap ap
  change (optMap (apEntry (closeRow a).1 3) r.1).map (fun s=>(s,r.2))=_
  have eq := optMap_eq_map (f:=apEntry (closeRow a).1 3) (g:=(a+·)) (l:=r.1) (fun x m=>close_entry lo (bd x m))
  rw [eq]
  rfl

theorem close_span {H : Pat} (h : Valid H) :
    spanRows (host H) (closeRow (off H))=H.drop 1 := by
  change ((host H).drop (2-1)).take (off H-2)=H.drop 1
  have l : 1≤H.length := by have :=h.base_len;omega
  unfold host leaf
  rw [List.drop_append_of_le_length (by simp),List.drop_append_of_le_length l,List.append_assoc]
  rw [show off H-2=(H.drop 1).length by simp [off],List.take_left]

theorem close_copy {H : Pat} (h : Valid H) :
    copied (close H)=some (shadow H H) := by
  unfold close
  rw [copy_span (close_valid h) (by change 0<2;omega) (leaf_valid (leaf_valid h)).base_len,close_span h]
  have b := valid_suffix_bounds h (List.take_append_drop 1 H).symm (rfl : (H.take 1).length+1=(H.take 1).length+1)
  have l : 2≤H.length := h.base_len
  have e := optMap_eq_map (f:=remap (closeRow (off H))) (g:=tr (off H)) (l:=H.drop 1) (fun r m=>?_)
  · rw [e];rfl
  · apply close_remap (by unfold off;omega)
    intro x mx
    have b' := b r m x mx
    simp [List.length_take,List.length_drop,Nat.min_eq_left (by omega : 1≤H.length),off] at b' ⊢
    omega

theorem close_case {H : Pat} (h : Valid H) : Raw.case (close H)=.M := by
  rw [Raw.case,if_neg (by have :=h.base_len;simp [close,host,leaf]),close_copy h,if_neg (Option.some_ne_none _)]
  unfold close
  rw [kind_concat (by have :=h.base_len;simp [host,leaf])]
  rfl

theorem close_M {H : Pat} (h : Valid H) (s : Stable H) : M (close H)=some (shadow H H) :=
  M_of_stable_copy (close_copy h) (shadow_stable h s h s)

/-- Exact rank across the genuine cut-two seam: add the flat count
of the entire source plus three, not the native rank of that source. -/
theorem close_rank {H : Pat} {k : ℕ} (f : Flat H k) {x : O} (r : HasRankRaw H x) :
    HasRankRaw (close H) (x+((k+3:ℕ):O)) :=
  .trans (close_case f.valid) (close_M f.valid f.stable) (shadow_rank f f.valid f.stable r)

theorem flat_close {H : Pat} {k : ℕ} (f : Flat H k) : Flat (close H) (k+k+3) :=
  .move (flat_shadow f f) (leaf_valid (leaf_valid f.valid)) (close_valid f.valid)
    (close_stable f.valid f.stable) (by change 2≤2;omega) (close_case f.valid) (close_copy f.valid)

#print axioms close_copy
#print axioms close_rank
#print axioms flat_close
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
