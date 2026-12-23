import LogicUnity.CrossRepo.DotCrossRootWideSeamComplete
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawLinearExpansion
open DotCrossRootUnstableOmegaMoves
open scoped Ordinal
theorem normalize_wide_suffix {U D X : Pat} (u : Valid U) (v : Valid (base++D)) (iso : WideBody D)
    (h : Normalizes (base++D) X) :
    ∃ E, X=base++E ∧ WideBody E ∧ Normalizes (inflate U D) (inflate U E) := by
  induction h with
  | refl => exact ⟨D,rfl,iso,.refl⟩
  | @tail P Q track last ih =>
    obtain ⟨E,rfl,isol,norm⟩ := ih
    have vv := completes_valid track v
    cases last with
    | atRow i fit awake =>
      have low := suitable_after_base vv fit awake
      let k := i-2
      have kn : k<E.length := by simp only [List.length_append,show base.length=2 by decide] at fit;omega
      have ix : i=2+k := by dsimp [k];omega
      have ready : suitable E[k].1=true := by
        rw [List.getElem_append_right (show base.length ≤ i from low)] at awake
        exact awake
      obtain ⟨Y,c,d,j⟩ := completion_wide u vv isol kn ready
      have fit' : U.length+k<(inflate U E).length := by simp only [inflate,Lift,List.length_append,List.length_map];omega
      have aw' : suitable (inflate U E)[U.length+k].1=true := by
        simpa only [inflate,Lift,List.getElem_append_right (Nat.le_add_right ..),
          Nat.add_sub_cancel_left,List.getElem_map,mapRow,suitable,List.length_map] using ready
      have mv : CompleteStep (inflate U E) (inflate U Y) := d ▸ CompleteStep.atRow _ fit' aw'
      exact ⟨Y,by rw [ix,show 2+k+1=k+3 by omega,c],j,norm.tail mv⟩

/-- Canonical completion is multiplicative for isolated concatenation,
with no stability requirement on either input. -/
theorem canonical_inflate_wide {U D : Pat} (u : Valid U) (v : Valid (base++D)) (iso : WideBody D) :
    ∃ E, canonical (base++D)=base++E ∧ WideBody E ∧
      canonical (inflate U D)=inflate (canonical U) E := by
  have un := canonical_path U
  have uv := completes_valid un u
  obtain ⟨E,e,ix,path⟩ := normalize_wide_suffix uv v iso (canonical_path (base++D))
  have stE : Stable (base++E) := e ▸ canonical_stable v
  have vE : Valid (base++E) := e ▸ completes_valid (canonical_path _) v
  have st' : Stable (inflate (canonical U) E) := by
    exact stable_after_copy vE stE uv.starts (canonical_stable u)
  have norm := (normalize_prefix u un D).trans path
  exact ⟨E,e,ix,unique_complete (inflate_valid u v) (canonical_path _) norm
    (canonical_stable (inflate_valid u v)) st'⟩

theorem wide_view {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (s : WideRow t) :
    WideActive t ∨ t=nodeRow 0 i ∨ ∃ a,3 ≤ a ∧ a < i ∧ t=nodeRow a i := by
  cases s with
  | active h=>exact .inl h
  | @root z len hi =>
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    have x : a=i := u.own
    have y : b=i+1 := u.next
    exact .inr (.inl (by simp [x,y,nodeRow]))
  | @node z len hi =>
    obtain ⟨p,a,b,rfl⟩ := List.length_eq_three.mp len
    have ph : 3 ≤ p := hi _ (by simp)
    have x : a=i := u.own
    have y : b=i+1 := u.next
    have inc := u.increasing
    have lt : p < i := by simp [Increasing,List.pairwise_cons,x,y] at inc;omega
    exact .inr (.inr ⟨p,ph,lt,by simp [x,y,nodeRow,show p≠0 by omega]⟩)


theorem root_lift (i d : ℕ) (h : 3 ≤ i) :
    mapRow (sh 3 d) (nodeRow 0 i)=nodeRow 0 (i+d) := by
  simp [nodeRow,sh,mapRow,show ¬i<3 by omega,show ¬i+1<3 by omega,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- Case classification itself transports on this wider class.
The only rows with a low cut are the two literal native nodes. -/
theorem same_case_wide {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (w : WideBody D) (ne : D≠[]) : Raw.case (inflate U D)=Raw.case (base++D) := by
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have r := rowAt_last vv
  have len := u.base_len
  rcases wide_view r (w t (by simp)) with h|e|⟨a,lo,fit,e⟩
  · have c1 := copy_at_base vv h.cut
    have c2 := copy_at_inflation u vv h.cut
    have k := kind_transport (Q:=inflate U D) (Q':=base++D) (a:=3) (d:=U.length-2)
      (by decide) t (by simp [inflate];omega) (by simp [base])
    rw [inflate_snoc,←List.append_assoc]
    have l1 : (base++D++[t]).length≠2 := by simp [base]
    have l2 : (inflate U D++[mapRow (sh 3 (U.length-2)) t]).length≠2 := by simp [inflate];omega
    rw [Raw.case,if_neg l2,c2,Raw.case,if_neg l1,c1,k]
    cases copiedBody D t <;> rfl
  · obtain ⟨A,eq⟩ := u.starts
    have big : 3≤(base++D).length+1 := by simp [base]
    have em := root_lift ((base++D).length+1) (U.length-2) big
    rw [e,inflate_snoc,em,←List.append_assoc]
    have dr : inflate U D=base++(A++Lift (U.length-2) D) := by simp only [inflate,←eq,List.append_assoc]
    rw [dr,case_node,case_node]
  · have big : 3≤(base++D).length+1 := by simp [base]
    obtain ⟨A,eq⟩ := u.starts
    have dr : inflate U D=base++(A++Lift (U.length-2) D) := by simp only [inflate,←eq,List.append_assoc]
    rw [e,inflate_snoc,node_lift a _ _ lo big,←List.append_assoc,dr,case_node,case_node,
      if_neg (by omega : a≠0),if_neg (by omega : a+(U.length-2)≠0)]

theorem M_context_wide {U D : Pat} {t : Row×ℕ} (u : Valid U)
    (v : Valid (base++D++[t])) (iso : WideBody D) (h : WideActive t) :
    ∃ out : Option Pat, M (base++D++[t])=out.map (base++·) ∧
      M (inflate U (D++[t]))=out.map (inflate (canonical U)) ∧
      ∀ Y,out=some Y→WideBody Y := by
  have lo := h.cut
  have c1 := copy_at_base v lo
  have c2 := (inflate_snoc U D t) ▸ copy_at_inflation u v lo
  cases e : copiedBody D t with
  | none =>
    rw [e] at c1 c2
    exact ⟨none,by rw [M_as_canonical,c1];rfl,by rw [M_as_canonical,c2];rfl,by simp⟩
  | some W =>
    rw [e] at c1 c2
    have vv : Valid (base++(D++W)) := by simpa only [List.append_assoc] using copied_valid v c1
    have ww := wide_append iso (copiedBody_wide v h iso e)
    obtain ⟨Y,p,q,done⟩ := canonical_inflate_wide u vv ww
    refine ⟨some Y,?_,?_,fun Z eq=>Option.some.inj eq ▸ q⟩
    · rw [M_as_canonical,c1];simp only [Option.map_some,List.append_assoc,p]
    · rw [M_as_canonical,c2];simp only [Option.map_some,done]

theorem context_step_wide {U D : Pat} (u : Valid U) (v : Valid (base++D)) (iso : WideBody D)
    (ne : D≠[]) (m : ℕ) :
    ∃ out : Option Pat, rawStep (base++D) m=out.map (base++·) ∧
      rawStep (inflate U D) m=out.map (inflate (seam (base++D) U)) ∧
      ∀ Y,out=some Y→WideBody Y := by
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have vb := vv.dropLast (by simp [base])
  rw [List.dropLast_concat] at vb
  have old : WideBody D := fun r h=>iso r (List.mem_append_left _ h)
  have k := same_case_wide u v iso (by simp)
  have eq : inflate U (D++[t])=inflate U D++[mapRow (sh 3 (U.length-2)) t] := inflate_snoc .. 
  cases cl : Raw.case (base++(D++[t])) with
  | zero =>
    have l : (base++(D++[t])).length=2 := by
      by_contra h
      simp only [Raw.case,if_neg h] at cl
      split at cl
      · contradiction
      unfold Raw.kind at cl
      rw [if_neg h] at cl
      split at cl <;> try contradiction
      split at cl <;> (try contradiction)
      split at cl <;> contradiction
    simp [base] at l
  | del =>
    have s : seam (base++(D++[t])) U=U := by simp [seam,cl]
    refine ⟨if m=0 then some D else none,?_,?_,?_⟩
    · rw [rawStep,cl,←List.append_assoc,List.dropLast_concat]
      split_ifs <;> rfl
    · rw [rawStep,k,cl,s,eq,List.dropLast_concat]
      split_ifs <;> rfl
    · intro Y e;split at e
      · exact Option.some.inj e ▸ old
      · contradiction
  | successor =>
    have s : seam (base++(D++[t])) U=U := by simp [seam,cl]
    refine ⟨if m=0 then some D else none,?_,?_,?_⟩
    · rw [rawStep,cl,←List.append_assoc,List.dropLast_concat]
      split_ifs <;> rfl
    · rw [rawStep,k,cl,s,eq,List.dropLast_concat]
      split_ifs <;> rfl
    · intro Y e;split at e
      · exact Option.some.inj e ▸ old
      · contradiction
  | M =>
    have s : seam (base++(D++[t])) U=canonical U := by simp [seam,cl]
    have act : WideActive t := by
      rcases wide_view (rowAt_last vv) (iso t (by simp)) with h|h|⟨a,lo,fit,h⟩
      · exact h
      · rw [h,←List.append_assoc,case_node] at cl;contradiction
      · rw [h,←List.append_assoc,case_node,if_neg (by omega : a≠0)] at cl;contradiction
    obtain ⟨o,c,d,h⟩ := M_context_wide u vv old act
    refine ⟨if m=0 then o else none,?_,?_,?_⟩
    · rw [rawStep,cl,←List.append_assoc,c]; split_ifs <;> rfl
    · rw [rawStep,k,cl,s,d];split_ifs <;> rfl
    · intro Y e;split at e
      · exact h Y e
      · contradiction
  | limit =>
    have s : seam (base++(D++[t])) U=U := by simp [seam,cl]
    obtain ⟨a,lo,fit,form⟩ := limit_row_form v cl
    have dL : (base++(D++[t])).dropLast=base++D := by rw [←List.append_assoc,List.dropLast_concat]
    have et : t = nodeRow a (base++D).length.succ := by
      rw [dL,←List.append_assoc] at form
      have e := (List.append_cancel_left form)
      simp only [List.singleton_inj] at e
      simpa only [List.length_append,List.length_singleton,Nat.succ_eq_add_one] using e
    have fit' : a≤(base++D).length := by simpa only [dL] using fit
    have fitN : a<(base++D).length+1 := by omega
    have hi : 3≤(base++D).length+1 := by simp [base]
    obtain ⟨o,c,e,done⟩ := iterate_wide u vb old lo fitN (m+1)
    rw [rawStep,cl,rawStep,k,cl,s]
    refine ⟨o,?_,?_,done⟩
    · rw [et]
      simpa only [E,←List.append_assoc,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (by omega : a≠0),fromEnd,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
        List.length_cons,List.length_nil,show 6-3=3 by decide] using c
    · rw [eq,et,node_lift a _ _ lo hi]
      simpa only [E,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (by omega : a+(U.length-2)≠0),fromEnd,List.getD,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.getD_some,List.length_cons,List.length_nil,show 6-3=3 by decide] using e


#print axioms canonical_inflate_wide
#print axioms same_case_wide
#print axioms context_step_wide
end LogicUnity.CrossRepo.DotCrossRootWideSeam
