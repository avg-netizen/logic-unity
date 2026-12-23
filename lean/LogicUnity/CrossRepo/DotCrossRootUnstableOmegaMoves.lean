import LogicUnity.CrossRepo.RawIsolatedProduct
import LogicUnity.CrossRepo.RawCompletionConfluence
import LogicUnity.CrossRepo.RoadCrossRootJointParts
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy
open RawStableFrontier RawStableCopy RawStableSweep RawCompletionNormal RawCompletionPrefix
open RawNormalizationReduction RawCompletionConfluence RawCompletionTransport RawCompletionLocality
open RawSpineCompletion RawLinearExpansion RawOrderedCopy RawReplicaSweep RawAffineTransient RawCallOrder RawLiteralReach
open RawTransientClosure RawIsolatedProduct
open scoped Ordinal

/-- A completion in the prefix shifts every live suffix address
uniformly, even if the prefix is itself unstable. -/
theorem fullcomp_inflate_prefix {U D : Pat} (u : Valid U) {i : ℕ} (fit : i<U.length)
    (awake : suitable U[i].1=true) :
    fullcomp (inflate U D) (i+1)=inflate (fullcomp U (i+1)) D := by
  have len := u.base_len
  have ib := suitable_after_base u fit awake
  have f := fullcomp_append (D:=Lift (U.length-2) D) u fit awake
  change fullcomp (inflate U D) _ = _ at f
  rw [f]
  unfold inflate Lift
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨s,l⟩ := r
  simp only [Function.comp_apply,mapRow,laterRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  have size := full_length fit
  dsimp only at size
  unfold sh bump
  simp only [Function.comp_apply]
  split_ifs <;> omega

theorem normalize_prefix {U V : Pat} (u : Valid U) (h : Normalizes U V) (D : Pat) :
    Normalizes (inflate U D) (inflate V D) := by
  induction h with
  | refl => exact .refl
  | @tail P Q path step ih =>
    cases step with
    | atRow i fit awake =>
      have vv := completes_valid path u
      have fi : i<(inflate P D).length := by simp only [inflate,Lift,List.length_append,List.length_map];omega
      have a : suitable (inflate P D)[i].1=true := by
        rwa [show (inflate P D)[i]=P[i] by exact List.getElem_append_left fit]
      exact ih.tail (fullcomp_inflate_prefix (D:=D) vv fit awake ▸ CompleteStep.atRow i fi a)

/-- The isolated suffix can be normalized in any valid context
without inspecting or changing it. -/
theorem normalize_suffix {U D X : Pat} (u : Valid U) (v : Valid (base++D)) (iso : Isolated D)
    (h : Normalizes (base++D) X) :
    ∃ E, X=base++E ∧ Isolated E ∧ Normalizes (inflate U D) (inflate U E) := by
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
      obtain ⟨Y,c,d,j⟩ := completion_at_cut u vv isol kn ready
      have fit' : U.length+k<(inflate U E).length := by simp only [inflate,Lift,List.length_append,List.length_map];omega
      have aw' : suitable (inflate U E)[U.length+k].1=true := by
        simpa only [inflate,Lift,List.getElem_append_right (Nat.le_add_right ..),
          Nat.add_sub_cancel_left,List.getElem_map,mapRow,suitable,List.length_map] using ready
      have mv : CompleteStep (inflate U E) (inflate U Y) := d ▸ CompleteStep.atRow _ fit' aw'
      exact ⟨Y,by rw [ix,show 2+k+1=k+3 by omega,c],j,norm.tail mv⟩

/-- Canonical completion is multiplicative for isolated concatenation,
with no stability requirement on either input. -/
theorem canonical_inflate {U D : Pat} (u : Valid U) (v : Valid (base++D)) (iso : Isolated D) :
    ∃ E, canonical (base++D)=base++E ∧ Isolated E ∧
      canonical (inflate U D)=inflate (canonical U) E := by
  have un := canonical_path U
  have uv := completes_valid un u
  obtain ⟨E,e,ix,path⟩ := normalize_suffix uv v iso (canonical_path (base++D))
  have stE : Stable (base++E) := e ▸ canonical_stable v
  have vE : Valid (base++E) := e ▸ completes_valid (canonical_path _) v
  have st' : Stable (inflate (canonical U) E) := by
    exact stable_after_copy vE stE uv.starts (canonical_stable u)
  have norm := (normalize_prefix u un D).trans path
  exact ⟨E,e,ix,unique_complete (inflate_valid u v) (canonical_path _) norm
    (canonical_stable (inflate_valid u v)) st'⟩

theorem canonical_base : canonical base=base :=
  (stable_fixed (stable_of_local (by decide)) (canonical_path base)).symm

theorem M_as_canonical {P : Pat} : M P=(copied P).map canonical := by
  rfl

#print axioms fullcomp_inflate_prefix
#print axioms normalize_prefix
#print axioms normalize_suffix
#print axioms canonical_inflate
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves

namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawCompletionNormal RawCompletionPrefix RawNormalizationReduction RawCompletionConfluence
open RawCompletionTransport RawCompletionLocality RawOrderedCopy RawReplicaSweep RawAffineTransient
open RawCallOrder RawLiteralReach RawTransientClosure RawIsolatedProduct RawLinearExpansion
open scoped Ordinal

theorem shell_view {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (s : Shell t) :
    Active t ∨ t=nodeRow 0 i ∨ ∃ a,3 ≤ a ∧ a < i ∧ t=nodeRow a i := by
  cases s with
  | high h=>exact .inl (.inl h)
  | mixed step fit h=>exact .inl (.inr ⟨_,step,fit,h,rfl⟩)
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

theorem node_lift (a i d : ℕ) (ha : 3 ≤ a) (hi : 3 ≤ i) :
    mapRow (sh 3 d) (nodeRow a i)=nodeRow (a+d) (i+d) := by
  simp [nodeRow,sh,mapRow,show a≠0 by omega,show ¬a<3 by omega,show ¬i<3 by omega,
    show ¬i+1<3 by omega,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem M_context {U D : Pat} {t : Row×ℕ} (u : Valid U)
    (v : Valid (base++D++[t])) (iso : Isolated D) (h : Active t) :
    ∃ out : Option Pat, M (base++D++[t])=out.map (base++·) ∧
      M (inflate U (D++[t]))=out.map (inflate (canonical U)) ∧
      ∀ Y,out=some Y→Isolated Y := by
  have lo := active_cut (rowAt_last v) h
  have c1 := copy_at_base v lo
  have c2 := (inflate_snoc U D t) ▸ copy_at_inflation u v lo
  cases e : copiedBody D t with
  | none =>
    rw [e] at c1 c2
    exact ⟨none,by rw [M_as_canonical,c1];rfl,by rw [M_as_canonical,c2];rfl,by simp⟩
  | some W =>
    rw [e] at c1 c2
    have vv : Valid (base++(D++W)) := by simpa only [List.append_assoc] using copied_valid v c1
    have ww := isolated_append iso (copiedBody_isolated v h iso e)
    obtain ⟨Y,p,q,done⟩ := canonical_inflate u vv ww
    refine ⟨some Y,?_,?_,fun Z eq=>Option.some.inj eq ▸ q⟩
    · rw [M_as_canonical,c1];simp only [Option.map_some,List.append_assoc,p]
    · rw [M_as_canonical,c2];simp only [Option.map_some,done]

def seam (P U : Pat) : Pat := if Raw.case P=.M then canonical U else U

/-- A raw call in an isolated suffix acts identically on the suffix,
but a genuine M switches the entire prefix to canonical completion.
The condition Stable U is no longer needed. -/
theorem context_step {U D : Pat} (u : Valid U) (v : Valid (base++D)) (iso : Isolated D)
    (ne : D≠[]) (m : ℕ) :
    ∃ out : Option Pat, rawStep (base++D) m=out.map (base++·) ∧
      rawStep (inflate U D) m=out.map (inflate (seam (base++D) U)) ∧
      ∀ Y,out=some Y→Isolated Y := by
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have vb := vv.dropLast (by simp [base])
  rw [List.dropLast_concat] at vb
  have old : Isolated D := fun r h=>iso r (List.mem_append_left _ h)
  have k := same_case_above u v iso (by simp)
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
    have act : Active t := by
      rcases shell_view (rowAt_last vv) (iso t (by simp)) with h|h|⟨a,lo,fit,h⟩
      · exact h
      · rw [h,←List.append_assoc,case_node] at cl;contradiction
      · rw [h,←List.append_assoc,case_node,if_neg (by omega : a≠0)] at cl;contradiction
    obtain ⟨o,c,d,h⟩ := M_context u vv old act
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
    obtain ⟨o,c,e,done⟩ := iterate_at_cut u vb old lo fitN (m+1)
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

#print axioms M_context
#print axioms context_step
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves

namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open DotCrossRootUnstableOmegaMoves
open scoped Ordinal
private abbrev O := Ordinal.{0}

noncomputable def amount (u : O) : Option O → O
  | none => 0
  | some x => u+x

noncomputable def up (a : Option O) : Option O := a.map (·+1)

noncomputable def join (f : ℕ→Option O) : Option O := by
  classical
  exact if ∃ n,(f n).isSome=true then some (⨆ n,(f n).getD 0) else none

noncomputable def eval (u v : O) (a b : Option O) : O := max (amount u a) (amount v b)

theorem join_some (f : ℕ→Option O) : (join f).isSome=true ↔ ∃ n,(f n).isSome=true := by
  classical
  unfold join
  split <;> simp_all

theorem amount_join (u : O) (f : ℕ→Option O) : amount u (join f)=⨆ n,amount u (f n) := by
  classical
  unfold join
  split
  next h =>
    rw [amount,Ordinal.add_iSup]
    apply le_antisymm
    · obtain ⟨m,hm⟩ := h
      obtain ⟨a,ea⟩ := Option.isSome_iff_exists.mp hm
      apply Ordinal.iSup_le
      intro n
      cases he : f n with
      | none =>
        simp only [Option.getD_none,add_zero]
        exact (show u≤amount u (f m) from by rw [ea,amount];exact le_self_add).trans (Ordinal.le_iSup _ m)
      | some b =>
        simp only [Option.getD_some]
        exact (show u+b≤amount u (f n) from by rw [he,amount]).trans (Ordinal.le_iSup _ n)
    · apply Ordinal.iSup_le
      intro n
      cases he : f n with
      | none => simp [amount,he]
      | some b =>
        simpa only [he,amount,Option.getD_some] using (Ordinal.le_iSup (fun m=>u+(f m).getD 0) n)
  next h =>
    rw [amount]
    apply le_antisymm zero_le
    exact Ordinal.iSup_le fun n=>by
      cases e : f n with
      | none => simp [amount,e]
      | some a => exact (h ⟨n,by rw [e];rfl⟩).elim

theorem eval_join (u v : O) (f g : ℕ→Option O) :
    eval u v (join f) (join g)=⨆ n,eval u v (f n) (g n) := by
  unfold eval
  rw [amount_join,amount_join]
  apply le_antisymm
  · exact max_le (Ordinal.iSup_le fun n=>(le_max_left ..).trans (Ordinal.le_iSup _ n))
      (Ordinal.iSup_le fun n=>(le_max_right ..).trans (Ordinal.le_iSup _ n))
  · exact Ordinal.iSup_le fun n=> max_le_max (Ordinal.le_iSup _ n) (Ordinal.le_iSup _ n)

theorem eval_up (u v : O) (a b : Option O) (present : a.isSome=true ∨ b.isSome=true) :
    eval u v (up a) (up b)=eval u v a b+1 := by
  cases a <;> cases b
  · simp at present
  · simp [eval,amount,up,add_assoc]
  · simp [eval,amount,up,add_assoc]
  · simp only [up,Option.map_some,eval,amount,←add_assoc]
    rcases le_total (u+_) (v+_) with h|h
    · rw [max_eq_right h,max_eq_right (add_le_add_left h _)]
    · rw [max_eq_left h,max_eq_left (add_le_add_left h _)]

/-- Stopped gains measured at two different seams. A successful M
returns through the completed prefix, never through the raw one.
The absence of a channel is distinct from one of rank zero. -/
inductive Gain : Pat → Option O → Option O → Prop
  | cut : Gain [] (some 0) none
  | del {D E : Pat} {a b : Option O}
      (ne : D≠[]) (k : Raw.case (base++D)=.del) (move : rawStep (base++D) 0=some (base++E))
      (i : Isolated E) (h : Gain E a b) : Gain D a b
  | succ {D E : Pat} {a b : Option O}
      (ne : D≠[]) (k : Raw.case (base++D)=.successor) (move : rawStep (base++D) 0=some (base++E))
      (i : Isolated E) (h : Gain E a b) : Gain D (up a) (up b)
  | reset {D E : Pat} {b : O}
      (ne : D≠[]) (k : Raw.case (base++D)=.M) (move : M (base++D)=some (base++E))
      (i : Isolated E) (h : HasRankRaw (base++E) b) : Gain D none (some b)
  | lim {D : Pat} {W : ℕ→Pat} {f g : ℕ→Option O}
      (ne : D≠[]) (k : Raw.case (base++D)=.limit)
      (move : ∀ n,Raw.E (base++D) (n+1)=some (base++W n))
      (i : ∀ n,Isolated (W n)) (h : ∀ n,Gain (W n) (f n) (g n)) : Gain D (join f) (join g)

theorem Gain.present {D : Pat} {a b : Option O} (h : Gain D a b) :
    a.isSome=true ∨ b.isSome=true := by
  induction h with
  | cut => exact .inl rfl
  | del _ _ _ _ _ ih => exact ih
  | succ _ _ _ _ _ ih => simpa [up] using ih
  | reset => exact .inr rfl
  | lim _ _ _ _ _ ih =>
    rcases ih 0 with a|b
    · exact .inl ((join_some _).mpr ⟨0,a⟩)
    · exact .inr ((join_some _).mpr ⟨0,b⟩)

theorem lift_context {U D E : Pat} (u : Valid U) (v : Valid (base++D)) (iso : Isolated D)
    (ne : D≠[]) {m : ℕ} (h : rawStep (base++D) m=some (base++E)) :
    rawStep (inflate U D) m=some (inflate (seam (base++D) U) E) := by
  obtain ⟨out,e,f,ok⟩ := context_step u v iso ne m
  rw [h] at e
  obtain ⟨X,x,r⟩ := Option.map_eq_some_iff.mp e.symm
  obtain rfl := List.append_cancel_left r
  simpa [x] using f

theorem suffix_context {D Q : Pat} (v : Valid (base++D)) (iso : Isolated D) (ne : D≠[])
    {m : ℕ} (h : rawStep (base++D) m=some Q) :
    ∃ E,Q=base++E ∧ Isolated E := by
  have vb : Valid base := valid_iff_syntax.mpr (by decide)
  obtain ⟨out,e,f,ok⟩ := context_step vb v iso ne m
  rw [h] at e
  obtain ⟨X,x,r⟩ := Option.map_eq_some_iff.mp e.symm
  exact ⟨X,r.symm,ok X x⟩

/-- The channels always exist on ranked isolated source bodies.
The recursion stops immediately at an actual M. -/
theorem gain_exists {P : Pat} {x : O} (h : HasRankRaw P x) :
    ∀ {D : Pat},P=base++D→Valid P→Isolated D→∃ a b,Gain D a b := by
  induction h with
  | @zero P cl =>
    intro D eq v iso
    subst P
    by_cases en : D=[]
    · subst D;exact ⟨_,_,.cut⟩
    · have vb : Valid base := valid_iff_syntax.mpr (by decide)
      have cc := same_case_above vb v iso en
      -- a nonempty valid body cannot be zero
      have len : (base++D).length=2 := by
        by_contra ne
        simp only [Raw.case,if_neg ne] at cl
        split at cl
        · contradiction
        unfold Raw.kind at cl
        rw [if_neg ne] at cl
        split at cl <;> try contradiction
        split at cl <;> try contradiction
        split at cl <;> contradiction
      exact (en (List.length_eq_zero_iff.mp (by simpa only [base,List.length_append,List.length_cons,List.length_nil,Nat.add_eq_left] using len))).elim
  | @del P x cl rk ih =>
    intro D eq v iso
    subst P
    have ne : D≠[] := by rintro rfl; exact (by decide : case (base++[] : Pat)≠.del) cl
    have st : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e,ei⟩ := suffix_context v iso ne st
    obtain ⟨a,b,h⟩ := ih e (raw_call_valid v st) ei
    exact ⟨a,b,.del ne cl (e ▸ st) ei h⟩
  | @succ P x cl rk ih =>
    intro D eq v iso
    subst P
    have ne : D≠[] := by rintro rfl; exact (by decide : case (base++[] : Pat)≠.successor) cl
    have st : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e,ei⟩ := suffix_context v iso ne st
    obtain ⟨a,b,h⟩ := ih e (raw_call_valid v st) ei
    exact ⟨_,_,.succ ne cl (e ▸ st) ei h⟩
  | @trans P Q x cl m rk ih =>
    intro D eq v iso
    subst P
    have ne : D≠[] := by rintro rfl; exact (by decide : case (base++[] : Pat)≠.M) cl
    have st : rawStep (base++D) 0=some Q := by simp [rawStep,cl,m]
    obtain ⟨E,e,ei⟩ := suffix_context v iso ne st
    exact ⟨_,_,.reset ne cl (e ▸ m) ei (e ▸ rk)⟩
  | @lim P f q cl m rk ih =>
    intro D eq v iso
    subst P
    have ne : D≠[] := by rintro rfl; exact (by decide : case (base++[] : Pat)≠.limit) cl
    have st (n : ℕ) : rawStep (base++D) n=some (q n) := by simp [rawStep,cl,m]
    have aux (n : ℕ) : ∃ E, q n=base++E ∧ Isolated E ∧ ∃ a b,Gain E a b := by
      obtain ⟨E,e,ei⟩ := suffix_context v iso ne (st n)
      exact ⟨E,e,ei,ih n e (raw_call_valid v (st n)) ei⟩
    choose E eq i a b g using aux
    exact ⟨_,_,.lim ne cl (fun n=>eq n ▸ m n) i g⟩

#print axioms Gain.present
#print axioms gain_exists
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain

namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open DotCrossRootUnstableOmegaMoves
open scoped Ordinal

/-- Exact context law, including the first genuine completion of an
unstable prefix. Only the prefix rank for a present channel is needed. -/
theorem Gain.sound {D : Pat} {a b : Option O} (h : Gain D a b)
    {U : Pat} (u : Valid U) (v : Valid (base++D)) (iso : Isolated D)
    {r c : O} (ru : a.isSome=true→HasRankRaw U r)
    (rc : b.isSome=true→HasRankRaw (canonical U) c) :
    HasRankRaw (inflate U D) (eval r c a b) := by
  induction h with
  | cut =>
    simpa [inflate,Lift,eval,amount] using ru rfl
  | @del D E a b ne k move i h ih =>
    have vx := raw_call_valid v move
    have cx := same_case_above u v iso ne
    have t := lift_context u v iso ne move
    rw [seam,if_neg (by rw [k];decide),rawStep,cx,k] at t
    have eq : (inflate U D).dropLast=inflate U E := Option.some.inj t
    exact .del (cx.trans k) (eq.symm ▸ ih vx i ru rc)
  | @succ D E a b ne k move i h ih =>
    have vx := raw_call_valid v move
    have cx := same_case_above u v iso ne
    have t := lift_context u v iso ne move
    rw [seam,if_neg (by rw [k];decide),rawStep,cx,k] at t
    have eq : (inflate U D).dropLast=inflate U E := Option.some.inj t
    rw [eval_up r c a b h.present]
    exact .succ (cx.trans k) (eq.symm ▸ ih vx i
      (fun p=>ru (by simpa [up] using p)) (fun p=>rc (by simpa [up] using p)))
  | @reset D E b ne k move i h =>
    have m : rawStep (base++D) 0=some (base++E) := by simp [rawStep,k,move]
    have vx := raw_call_valid v m
    have t := lift_context u v iso ne m
    have cx := same_case_above u v iso ne
    rw [seam,if_pos k,rawStep,cx,k] at t
    have bu := completes_valid (canonical_path U) u
    have br := add_isolated bu (canonical_stable u) vx i (rc rfl) h
    simpa [eval,amount] using HasRankRaw.trans (cx.trans k) t br
  | @lim D W f g ne k move i h ih =>
    have cx := same_case_above u v iso ne
    rw [eval_join]
    refine .lim _ (fun n=>inflate U (W n)) (cx.trans k) ?_ ?_
    · intro n
      have m : rawStep (base++D) n=some (base++W n) := by simp [rawStep,k,move n]
      have t := lift_context u v iso ne m
      rwa [seam,if_neg (by rw [k];decide),rawStep,cx,k] at t
    · intro n
      have m : rawStep (base++D) n=some (base++W n) := by simp [rawStep,k,move n]
      exact ih n (raw_call_valid v m) (i n)
        (fun p=>ru ((join_some _).mpr ⟨n,p⟩)) (fun p=>rc ((join_some _).mpr ⟨n,p⟩))

theorem Gain.raw_rank {D : Pat} {a b : Option O} (h : Gain D a b)
    (v : Valid (base++D)) (iso : Isolated D) :
    HasRankRaw (base++D) (eval 0 0 a b) := by
  have rb : HasRankRaw base 0 := .zero (by decide)
  rw [←inflate_base D]
  exact h.sound (valid_iff_syntax.mpr (by decide)) v iso (fun _=>rb) (fun _=>canonical_base.symm ▸ rb)

/-- Erase any unstable prefix from a ranked inflated tape. On M, the
induction simply rebases to the completed prefix. -/
theorem erase_ranked_any {U D : Pat} (u : Valid U) (v : Valid (base++D)) (iso : Isolated D)
    (r : Ranked (inflate U D)) : Ranked (base++D) := by
  have acc := (ranked_iff_acc (inflate_valid u v)).mp r
  suffices ∀ P, Acc (StepR rawStep) P → ∀ U D, P=inflate U D →
      Valid U → Valid (base++D) → Isolated D → Acc (StepR rawStep) (base++D) from
    (ranked_iff_acc v).mpr (this _ acc _ _ rfl u v iso)
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro U D eq u v iso
    apply Acc.intro
    intro Q step
    obtain ⟨m,h⟩ := step
    have ne : D≠[] := by
      rintro rfl
      change rawStep base m=some Q at h
      simp [rawStep,show Raw.case base=.zero by decide] at h
    obtain ⟨E,e,ei⟩ := suffix_context v iso ne h
    subst Q
    have t := lift_context u v iso ne h
    have vs : Valid (seam (base++D) U) := by
      unfold seam;split
      · exact completes_valid (canonical_path U) u
      · exact u
    exact ih _ ⟨m,eq.symm ▸ t⟩ _ _ rfl vs (raw_call_valid v h) ei

/-- A present reset channel really reaches a tape over the completed
prefix. In particular completion rank is not a gratuitous hypothesis
if a ranked repeated-body tape actually uses that channel. -/
theorem Gain.reset_reach {D : Pat} {a b : Option O} (h : Gain D a b)
    {U : Pat} (u : Valid U) (v : Valid (base++D)) (iso : Isolated D)
    (present : b.isSome=true) :
    ∃ E,Isolated E ∧ Valid (base++E) ∧ Reaches (inflate U D) (inflate (canonical U) E) := by
  induction h with
  | cut => contradiction
  | @del D E a b ne k move i h ih =>
    have t := lift_context u v iso ne move
    rw [seam,if_neg (by rw [k];decide)] at t
    obtain ⟨W,iw,vw,rw⟩ := ih (raw_call_valid v move) i present
    exact ⟨W,iw,vw,rw.tail ⟨0,t⟩⟩
  | @succ D E a b ne k move i h ih =>
    have t := lift_context u v iso ne move
    rw [seam,if_neg (by rw [k];decide)] at t
    obtain ⟨W,iw,vw,rw⟩ := ih (raw_call_valid v move) i (by simpa [up] using present)
    exact ⟨W,iw,vw,rw.tail ⟨0,t⟩⟩
  | @reset D E b ne k move i h =>
    have m : rawStep (base++D) 0=some (base++E) := by simp [rawStep,k,move]
    have t := lift_context u v iso ne m
    rw [seam,if_pos k] at t
    exact ⟨E,i,raw_call_valid v m,.call ⟨0,t⟩⟩
  | @lim D W f g ne k move i h ih =>
    obtain ⟨n,p⟩ := (join_some _).mp present
    have m : rawStep (base++D) n=some (base++W n) := by simp [rawStep,k,move n]
    have t := lift_context u v iso ne m
    rw [seam,if_neg (by rw [k];decide)] at t
    obtain ⟨W',iw,vw,rw⟩ := ih n (raw_call_valid v m) (i n) p
    exact ⟨W',iw,vw,rw.tail ⟨n,t⟩⟩

#print axioms Gain.sound
#print axioms erase_ranked_any
#print axioms Gain.reset_reach
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaGain
