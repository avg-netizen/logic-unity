import LogicUnity.CrossRepo.DotCrossRootCrossingCopyCases
import LogicUnity.CrossRepo.DotCrossRootLowCutRank
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootInternalCompose
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawPersistentPrefix RawStablePrefixAccess
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal CheckedRawCallOrder
open DotCrossRootLowCut DotCrossRootCrossingCopy DotCrossRootWideSeam DotCrossRootWideSum
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem internalM_inflate_iff {U D : Pat} (u : Valid U) (v : Valid (base++D)) (ne : D≠[]) :
    InternalM (inflate U D)↔InternalM (base++D) := by
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have c := case_inflate_any u v (by simp)
  have d := u.base_len
  have eq : (base++(D++[t])).getLastD ([],0)=t := by rw [←List.append_assoc];exact List.getLastD_concat ..
  have eq' : (inflate U (D++[t])).getLastD ([],0)=mapRow (sh 3 (U.length-2)) t := by
    rw [inflate_snoc];exact List.getLastD_concat ..
  rw [InternalM,InternalM,c,eq,eq',cutLo_lift (rowAt_last vv)]
  constructor <;> intro h k
  · have e := h k
    unfold sh at e
    split at e <;> omega
  · have e := h k
    unfold sh
    split <;> omega

/-- All contextual successful calls reflect downstairs as long as
the current small body has an internal M. Validity supplies the
same required call index, not a guess at a representative child. -/
theorem reflect_internal_call {U D Q : Pat} (u : Valid U) (v : Valid (base++D)) (ne : D≠[])
    (w : InternalM (base++D)) {m : ℕ} (h : rawStep (inflate U D) m=some Q) :
    ∃ E,rawStep (base++D) m=some (base++E) ∧
      Q=inflate (seam (base++D) U) E := by
  have n := successful_needs h
  rw [needs,case_inflate_any u v ne] at n
  have n' : needs (base++D) m := n
  obtain ⟨R,e,vr⟩ := required_valid_call v n'
  obtain ⟨E,eq,c,h'⟩ := internal_step_any u v w e
  exact ⟨E,eq ▸ e,Option.some.inj (h.symm.trans h')⟩

theorem seam_valid {U D : Pat} (u : Valid U) : Valid (seam (base++D) U) := by
  unfold seam
  split
  · exact completes_valid (canonical_path _) u
  · exact u

theorem selected_prefix_step {U D E : Pat} (u : Valid U) (v : Valid (base++D))
    {m : ℕ} (h : rawStep (base++D) m=some (base++E)) :
    prefixFor (seam (base++D) U) E=prefixFor U D := by
  by_cases k : Raw.case (base++D)=.M
  · rw [seam,if_pos k,prefixFor_stable (canonical_stable u),prefixFor_M v k]
  · rw [seam,if_neg k,prefixFor_nonM v k h]

theorem selected_nil (U : Pat) : prefixFor U []=U := by
  simp [prefixFor,show noMOK base=true by decide]

theorem internal_tree_inflate_aux {P Q : Pat} (path : Reaches P Q) :
    ∀ U D, P=inflate U D → Valid U → Valid (base++D) →
      InternalTree (base++D) → InternalTree (prefixFor U D) → InternalM Q := by
  induction path with
  | refl =>
    intro U D e u v w p
    subst_vars
    by_cases z : D=[]
    · subst D
      simpa [inflate,Lift,selected_nil] using p U (.refl U)
    · exact (internalM_inflate_iff u v z).mpr (w _ (.refl _))
  | tail path edge ih =>
    intro U D e u v w p
    by_cases z : D=[]
    · subst D
      have eq : inflate U []=U := by simp [inflate,Lift]
      rw [selected_nil] at p
      exact p _ (eq ▸ e ▸ (path.tail edge))
    · obtain ⟨m,h⟩ := edge
      rw [e] at h
      obtain ⟨E,call,eq⟩ := reflect_internal_call u v z (w _ (.refl _)) h
      have ad := selected_prefix_step (U:=U) u v call
      exact ih (seam (base++D) U) E eq (seam_valid u) (raw_call_valid v call)
        (internal_descends w (Reaches.call ⟨m,call⟩)) (ad.symm ▸ p)

theorem internal_tree_inflate {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (w : InternalTree (base++D)) (p : InternalTree (prefixFor U D)) :
    InternalTree (inflate U D) :=
  fun Q path=>internal_tree_inflate_aux path U D rfl u v w p

theorem internal_tree_erase_aux {P Q : Pat} (path : Reaches P Q) :
    ∀ U D, P=base++D → Valid U → Valid P → InternalTree (inflate U D) → InternalM Q := by
  induction path with
  | refl =>
    intro U D e u v w
    by_cases z : D=[]
    · subst D;subst_vars
      intro h;exact (by decide : Raw.case (base++[] : Pat)≠.M) h |>.elim
    · subst_vars
      exact (internalM_inflate_iff u v z).mp (w _ (.refl _))
  | tail path edge ih =>
    intro U D e u v w
    obtain ⟨m,h⟩ := edge
    rw [e] at h
    have z : D≠[] := by rintro rfl;change rawStep base m=some _ at h;simp [rawStep,show Raw.case base=.zero by decide] at h
    have vd : Valid (base++D) := e ▸ v
    have loc := (internalM_inflate_iff u vd z).mp (w _ (.refl _))
    obtain ⟨E,eq,kc,call⟩ := internal_step_any u vd loc h
    have vv := raw_call_valid vd h
    exact ih (seam (base++D) U) E eq (seam_valid u) vv (internal_descends w (Reaches.call ⟨m,call⟩))

theorem internal_tree_erase {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (w : InternalTree (inflate U D)) : InternalTree (base++D) :=
  fun Q path=>internal_tree_erase_aux path U D rfl u v w

#print axioms internalM_inflate_iff
#print axioms reflect_internal_call
#print axioms internal_tree_inflate
#print axioms internal_tree_erase
end LogicUnity.CrossRepo.DotCrossRootInternalCompose
