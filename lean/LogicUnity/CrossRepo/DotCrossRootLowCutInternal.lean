import LogicUnity.CrossRepo.DotCrossRootLowCutContext
import LogicUnity.CrossRepo.DotCrossRootWideSumClear
import LogicUnity.CrossRepo.DotCrossRootJunkCertified
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowCut
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawLinearExpansion RawAffineTransient RawReplicaSweep RawOrderedCopy RawAncestrySignatures
open DotCrossRootWideSum DotCrossRootJunkWord DotCrossRootWideSeam DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaSimple
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- High cut suffices for the actual classification even if the
row starts at 2 or an earlier row has arbitrary low cut. -/
theorem same_case_internal {U D : Pat} {t : Row×ℕ} (u : Valid U)
    (vv : Valid (base++D++[t])) (lo : 3≤cutLo t) :
    Raw.case (inflate U (D++[t]))=Raw.case (base++(D++[t])) := by
    have len := u.base_len
    have c1 := copy_at_base vv lo
    have c2 := copy_at_inflation u vv lo
    have k := kind_transport (Q:=inflate U D) (Q':=base++D) (a:=3) (d:=U.length-2)
      (by decide) t (by simp [inflate,Lift];omega) (by simp [base])
    rw [inflate_snoc,←List.append_assoc]
    have l1 : (base++D++[t]).length≠2 := by simp [base]
    have l2 : (inflate U D++[mapRow (sh 3 (U.length-2)) t]).length≠2 := by simp [inflate,Lift];omega
    rw [Raw.case,if_neg l2,c2,Raw.case,if_neg l1,c1,k]
    cases copiedBody D t <;> rfl

def InternalM (P : Pat) : Prop :=
  Raw.case P=.M → 3≤cutLo (P.getLastD ([],0))

def InternalTree (P : Pat) : Prop := ∀ Q, Reaches P Q → InternalM Q

theorem internal_descends {P Q : Pat} (h : InternalTree P) (m : Reaches P Q) :
    InternalTree Q := fun R p=>h R (m.trans p)

theorem clear_internal {P : Pat} (c : Clear P) : InternalTree P :=
  fun Q p e=>(c Q p e).elim

theorem M_context_internal {U D : Pat} {t : Row×ℕ} (u : Valid U)
    (v : Valid (base++D++[t])) (lo : 3≤cutLo t) :
    ∃ out : Option Pat, M (base++D++[t])=out.map (base++·) ∧
      M (inflate U (D++[t]))=out.map (inflate (canonical U)) := by
  have c1 := copy_at_base v lo
  have c2 := (inflate_snoc U D t) ▸ copy_at_inflation u v lo
  cases e : copiedBody D t with
  | none =>
    rw [e] at c1 c2
    exact ⟨none,by rw [M_as_canonical,c1];rfl,by rw [M_as_canonical,c2];rfl⟩
  | some W =>
    rw [e] at c1 c2
    have vv : Valid (base++(D++W)) := by simpa only [List.append_assoc] using copied_valid v c1
    obtain ⟨Y,p,done⟩ := canonical_inflate_any u vv
    refine ⟨some Y,?_,?_⟩
    · rw [M_as_canonical,c1];simp only [Option.map_some,List.append_assoc,p]
    · rw [M_as_canonical,c2];simp only [Option.map_some,done]

theorem internal_step_any {U D Q : Pat} (u : Valid U) (v : Valid (base++D))
    (cl : InternalM (base++D)) {m : ℕ} (h : rawStep (base++D) m=some Q) :
    ∃ E,Q=base++E ∧
      Raw.case (inflate U D)=Raw.case (base++D) ∧
      rawStep (inflate U D) m=some (inflate (seam (base++D) U) E) := by
  have ne : D≠[] := by rintro rfl;change rawStep base m=some Q at h;simp [rawStep,show Raw.case base=.zero by decide] at h
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have vd := vv.dropLast (by simp [base])
  rw [List.dropLast_concat] at vd
  have drop : (base++(D++[t])).dropLast=base++D := by rw [←List.append_assoc,List.dropLast_concat]
  have eI : inflate U (D++[t])=inflate U D++[mapRow (sh 3 (U.length-2)) t] := inflate_snoc ..
  have dropI : (inflate U (D++[t])).dropLast=inflate U D := by rw [eI,List.dropLast_concat]
  cases tag : Raw.case (base++(D++[t])) with
  | zero => exact (zero_ne (by simp) tag).elim
  | M =>
    have lo : 3≤cutLo t := by
      have e : (base++(D++[t])).getLastD ([],0)=t := by rw [←List.append_assoc]; exact List.getLastD_concat ..
      exact e ▸ cl tag
    have kc := same_case_internal u vv lo
    obtain ⟨out,e,f⟩ := M_context_internal u vv lo
    have h' : m=0 ∧ M (base++D++[t])=some Q := by
      have q : m=0 ∧ M (base++(D++[t]))=some Q := by simpa [rawStep,tag] using h
      simpa only [←List.append_assoc] using q
    rw [e] at h'
    obtain ⟨Y,p,eq⟩ := Option.map_eq_some_iff.mp h'.2
    refine ⟨Y,eq.symm,kc.trans tag,?_⟩
    simp [rawStep,kc,tag,seam,h'.1,f,p]
  | del =>
    have tag' : Raw.case (inflate U (D++[t]))=.del := del_context u vv (by rwa [List.append_assoc])
    have p : m=0 ∧ (base++(D++[t])).dropLast=Q := by simpa [rawStep,tag] using h
    have qe : Q=base++D := p.2.symm.trans drop
    exact ⟨D,qe,tag',by simp only [rawStep,tag',p.1,if_true,dropI,seam,tag,reduceCtorEq,if_false]⟩
  | successor =>
    have form := succ_form v tag
    rw [drop,←List.append_assoc] at form
    have et : t = nodeRow 0 ((base++D).length+1) := by
      simpa only [List.singleton_inj,List.length_append,List.length_singleton] using List.append_cancel_left form
    have tag' : Raw.case (inflate U (D++[t]))=.successor := by
      obtain ⟨A,eq⟩ := u.starts
      have dr : inflate U D=base++(A++Lift (U.length-2) D) := by simp only [inflate,←eq,List.append_assoc]
      rw [eI,et,root_lift _ _ (by simp [base]),dr,case_node,if_pos rfl]
    have p : m=0 ∧ (base++(D++[t])).dropLast=Q := by simpa [rawStep,tag] using h
    have qe : Q=base++D := p.2.symm.trans drop
    exact ⟨D,qe,tag',by simp only [rawStep,tag',p.1,if_true,dropI,seam,tag,reduceCtorEq,if_false]⟩
  | limit =>
    obtain ⟨a,lo,fit,form⟩ := limit_row_form v tag
    have et : t = nodeRow a ((base++D).length+1) := by
      rw [drop,←List.append_assoc] at form
      simpa only [List.singleton_inj,List.length_append,List.length_singleton] using List.append_cancel_left form
    have fit' : a≤(base++D).length := by simpa only [drop] using fit
    have fitN : a<(base++D).length+1 := by omega
    have hi : 3≤(base++D).length+1 := by simp [base]
    have tag' : Raw.case (inflate U (D++[t]))=.limit := by
      obtain ⟨A,eq⟩ := u.starts
      have dr : inflate U D=base++(A++Lift (U.length-2) D) := by simp only [inflate,←eq,List.append_assoc]
      rw [eI,et,node_lift a _ _ lo hi,dr,case_node,if_neg (by omega : a+(U.length-2)≠0)]
    obtain ⟨out,c,d⟩ := iterate_any u vd lo fitN (m+1)
    have c' : E (base++(D++[t])) (m+1)=out.map (base++·) := by
      rw [et]
      simpa only [E,←List.append_assoc,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (by omega : a≠0),fromEnd,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
        List.length_cons,List.length_nil,show 6-3=3 by decide] using c
    have d' : E (inflate U (D++[t])) (m+1)=out.map (inflate U) := by
      rw [eI,et,node_lift a _ _ lo hi]
      simpa only [E,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (by omega : a+(U.length-2)≠0),fromEnd,List.getD,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.getD_some,List.length_cons,List.length_nil,show 6-3=3 by decide] using d
    rw [rawStep,tag,c'] at h
    obtain ⟨E,p,r⟩ := Option.map_eq_some_iff.mp h
    exact ⟨E,r.symm,tag',by simp [rawStep,tag',d',p,seam,tag]⟩


#print axioms M_context_internal
#print axioms internal_step_any
end LogicUnity.CrossRepo.DotCrossRootLowCut
