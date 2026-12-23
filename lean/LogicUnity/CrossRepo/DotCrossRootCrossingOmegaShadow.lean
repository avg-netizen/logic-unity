import LogicUnity.CrossRepo.DotCrossRootCrossingCopyStable
import LogicUnity.CrossRepo.DotCrossRootLowBridgeMoves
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

def leaf (H : Pat) : Pat := H++[nodeRow 0 (H.length+1)]
def host (H : Pat) : Pat := leaf (leaf H)
def off (H : Pat) : ℕ := H.length+1
def tr (a : ℕ) (r : Row×ℕ) : Row×ℕ := mapRow (a+·) r
def shadow (H P : Pat) : Pat := host H++(P.drop 1).map (tr (off H))

theorem rowAt_leaf (i : ℕ) (lo : 3 ≤ i) : RowAt i (nodeRow 0 i) := by
  refine ⟨?_,by simp [nodeRow],rfl,rfl,by simp [nodeRow,StepAllowed]⟩
  simp [nodeRow,Increasing,List.pairwise_cons,show 0 < i by omega,show 1 < i by omega,show 2 < i by omega,show 2 ≤ i by omega]

theorem leaf_valid {H : Pat} (v : Valid H) : Valid (leaf H) :=
  valid_snoc v (rowAt_leaf _ (by have := v.base_len;omega))

theorem leaf_case {H : Pat} (v : Valid H) : Raw.case (leaf H)=.successor := by
  obtain ⟨D,e⟩ := v.starts
  rw [leaf,←e,case_node];rfl

theorem leaf_rank {H : Pat} {x : O} (v : Valid H) (h : HasRankRaw H x) :
    HasRankRaw (leaf H) (x+1) := by
  apply HasRankRaw.succ (leaf_case v)
  simpa [leaf] using h

theorem leaf_stable {H : Pat} (v : Valid H) (s : Stable H) : Stable (leaf H) := by
  apply stable_from_predecessors (leaf_valid v)
  intro r m su
  rcases List.mem_append.mp m with old|new
  · have h := stable_predecessors v s old su
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem old
    have vv := v.rows j hj
    rw [e] at vv
    have b := (gap_bounds vv su).2.1
    have hp : gapHi r-1<H.length := by omega
    unfold predecessor at *
    rw [List.getD_eq_getElem _ _ hp] at h
    rw [leaf,List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left hp]
    exact h
  · obtain rfl := List.mem_singleton.mp new
    change predecessor (leaf H) 2 ≤ 1
    obtain ⟨D,e⟩ := v.starts
    rw [leaf,←e]
    rfl

theorem host_len (H : Pat) : (host H).length=H.length+2 := by simp [host,leaf]
theorem shadow_len {H P : Pat} (v : Valid P) : (shadow H P).length=off H+P.length := by
  have := v.base_len
  simp only [shadow,host_len,List.length_append,List.length_map,List.length_drop,off]
  omega

theorem tr_rowAt {a i : ℕ} {r : Row×ℕ} (v : RowAt i r) : RowAt (a+i) (tr a r) := by
  refine ⟨List.Pairwise.map _ (fun x y xy => by omega) v.increasing,?_,?_,?_,?_⟩
  · simpa [tr,mapRow] using v.nontrivial
  · change fromEnd (r.1.map (a+·)) 2=a+i
    rw [fromEnd_map _ _ (by omega) (by have := v.nontrivial;omega),v.own]
  · change fromEnd (r.1.map (a+·)) 1=a+i+1
    rw [fromEnd_map _ _ (by omega) (by have := v.nontrivial;omega),v.next]
    omega
  · simpa [tr,mapRow] using v.step

theorem shadow_valid {H P : Pat} (h : Valid H) (v : Valid P) : Valid (shadow H P) := by
  have hv : Valid (host H) := leaf_valid (leaf_valid h)
  refine ⟨hv.starts.trans (List.prefix_append ..),?_⟩
  intro j fit
  by_cases old : j<(host H).length
  · change RowAt (j+1) ((host H++(P.drop 1).map (tr (off H)))[j])
    rw [List.getElem_append_left old];exact hv.rows j old
  · have hlen := host_len H
    have len := shadow_len (H:=H) v
    let k := j-(host H).length
    have kp : k+1<P.length := by dsimp [k,off] at *;omega
    have rr := tr_rowAt (a:=off H) (v.rows (k+1) kp)
    change RowAt (j+1) ((host H++(P.drop 1).map (tr (off H)))[j])
    rw [List.getElem_append_right (by omega),List.getElem_map,List.getElem_drop]
    have ee : P[1+(j-(host H).length)]=P[k+1] := by congr 1;dsimp [k];omega
    rw [ee]
    convert rr using 1 <;> dsimp [k,off] <;> omega

theorem shadow_predecessor {H P : Pat} (v : Valid P) {x : ℕ} (lo : 2 ≤ x) (hi : x≤P.length) :
    predecessor (shadow H P) (off H+x)=off H+predecessor P x := by
  have hlen := host_len H
  have len := shadow_len (H:=H) v
  have idx : x-1<P.length := by omega
  have rr := v.rows (x-1) idx
  unfold predecessor
  change fromEnd ((host H++(P.drop 1).map (tr (off H))).getD (off H+x-1) ([],0)).1 3=_
  have dst : (host H).length ≤ off H+x-1 := by unfold off;omega
  rw [List.getD_eq_getElem _ _ (by rw [←show shadow H P=host H++(P.drop 1).map (tr (off H)) from rfl];omega),List.getD_eq_getElem _ _ idx,
    List.getElem_append_right dst,List.getElem_map,List.getElem_drop]
  have e : 1+(off H+x-1-(host H).length)=x-1 := by unfold off;omega
  have eq : P[1+(off H+x-1-(host H).length)]=P[x-1] := by congr 1
  rw [eq,tr,mapRow,fromEnd_map _ _ (by omega) rr.nontrivial]

theorem shadow_stable {H P : Pat} (h : Valid H) (sh : Stable H) (v : Valid P) (s : Stable P) :
    Stable (shadow H P) := by
  have hv : Valid (host H) := leaf_valid (leaf_valid h)
  have hs : Stable (host H) := leaf_stable (leaf_valid h) (leaf_stable h sh)
  apply stable_from_predecessors (shadow_valid h v)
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
    change fromEnd ((host H++(P.drop 1).map (tr (off H))).getD (gapHi r-1) ([],0)).1 3 ≤ _
    rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left hp]
    exact k
  · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp new
    have mp := List.mem_of_mem_drop mt
    have sut : suitable t.1=true := by simpa [tr,mapRow,suitable] using su
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem mp
    have vv := v.rows j hj
    rw [e] at vv
    have b := (gap_bounds vv sut).2.1
    have lo := suitable_gapHi_ge_two vv sut
    have k := stable_predecessors v s mp sut
    have f := vv.step_fits
    have p := vv.step_pos
    have el : gapLo (tr (off H) t)=off H+gapLo t := by
      unfold tr mapRow gapLo
      rw [map_getD _ _ (by omega)]
    have eh : gapHi (tr (off H) t)=off H+gapHi t := by
      unfold tr mapRow gapHi
      rw [map_getD _ _ (by omega)]
    rw [el,eh,shadow_predecessor v lo (by omega)]
    omega

theorem shadow_snoc {H P : Pat} (v : Valid P) (r : Row×ℕ) :
    shadow H (P++[r])=shadow H P++[tr (off H) r] := by
  unfold shadow
  rw [List.drop_append_of_le_length (by have := v.base_len;omega),List.map_append]
  simp [List.append_assoc]

#print axioms shadow_valid
#print axioms shadow_stable
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
