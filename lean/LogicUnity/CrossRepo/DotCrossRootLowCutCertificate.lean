import LogicUnity.CrossRepo.DotCrossRootLowCutRepeat
import LogicUnity.CrossRepo.DotCrossRootWideSumCompiler
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowCut
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawOrderedCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawPersistentPrefix RawStablePrefixAccess
open RawAffineTransient RawReplicaSweep RawLinearExpansion
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootWideSeam DotCrossRootWideSeamCompiler DotCrossRootWideSum DotCrossRootWideSumCompiler
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem wide_reaches {P Q : Pat} (h : Reaches P Q) (v : Valid P)
    (w : ∃ D,P=base++D ∧ WideBody D) :
    Valid Q ∧ ∃ E,Q=base++E ∧ WideBody E := by
  induction h with
  | refl => exact ⟨v,w⟩
  | tail path edge ih =>
    obtain ⟨D,rfl,hw⟩ := w
    obtain ⟨m,mv⟩ := edge
    have ne : D≠[] := by
      rintro rfl
      simp [rawStep,show Raw.case base=.zero by decide] at mv
    obtain ⟨E,e,good,run⟩ := wide_lift (valid_iff_syntax.mpr (by decide) : Valid base) v hw ne mv
    exact ih (raw_call_valid v mv) ⟨E,e,good⟩

theorem wide_local {D : Pat} (v : Valid (base++D)) (w : WideBody D) :
    InternalM (base++D) := by
  intro cl
  have ne : D≠[] := by rintro rfl; exact (by decide : Raw.case (base++[] : Pat)≠.M) cl
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have cls := wide_view (rowAt_last vv) (w t (by simp))
  have eq : (base++(D++[t])).getLastD ([],0)=t := by rw [←List.append_assoc];exact List.getLastD_concat ..
  rw [eq]
  rcases cls with a|e|⟨a,ha,fit,e⟩
  · exact a.cut
  · rw [e,←List.append_assoc,case_node] at cl
    contradiction
  · rw [e,←List.append_assoc,case_node,if_neg (by omega : a≠0)] at cl
    contradiction

theorem wide_internal {D : Pat} (v : Valid (base++D)) (w : WideBody D) :
    InternalTree (base++D) := by
  intro Q reach
  obtain ⟨vq,E,rfl,he⟩ := wide_reaches reach v ⟨D,rfl,w⟩
  exact wide_local vq he

theorem internal_unary {P Q : Pat} (h : InternalM P) (no : Raw.case P≠.limit)
    (mv : rawStep P 0=some Q) (w : InternalTree Q) : InternalTree P := by
  intro R path
  cases path with
  | refl => exact h
  | tail path edge =>
    rename_i B
    obtain ⟨m,run⟩ := edge
    have eq : Q=B := by
      cases c : Raw.case P with
      | zero => simp [rawStep,c] at mv
      | del => simp [rawStep,c] at mv run;exact mv.symm.trans run.2
      | successor => simp [rawStep,c] at mv run;exact mv.symm.trans run.2
      | M => simp [rawStep,c] at mv run;exact Option.some.inj (mv.symm.trans run.2)
      | limit => exact (no c).elim
    exact w R (show Reaches Q R from eq.symm ▸ path)

/-- Executable certificate: the known unbounded Clear and Wide cases
are leaves; arbitrary unary front ends may be discharged by literal
moves with internal lower cuts. A limit outside those leaves is not
guessed from finitely many children. -/
def certifyInternal : ℕ→Pat→Bool
  | 0,P=>noMOK P || wideOK (P.drop 2)
  | n+1,P=>
    if noMOK P || wideOK (P.drop 2) then true
    else if Raw.case P≠.limit ∧ (Raw.case P=.M→3≤cutLo (P.getLastD ([],0))) then
      match rawStep P 0 with
      | none=>false
      | some Q=>certifyInternal n Q
    else false

theorem certify_leaf {P : Pat} (v : Valid P) (h : (noMOK P || wideOK (P.drop 2))=true) :
    InternalTree P := by
  rw [Bool.or_eq_true] at h
  rcases h with a|b
  · exact clear_internal ((noMOK_iff _ v).mp a)
  · obtain ⟨D,rfl⟩ := v.starts
    have d : (base++D).drop 2=D := by simp [base]
    exact wide_internal v ((wideOK_iff v).mp (d ▸ b))

theorem certifyInternal_sound : ∀ n {P : Pat},Valid P→certifyInternal n P=true→InternalTree P
  | 0,P,v,h=>certify_leaf v h
  | n+1,P,v,h=>by
    unfold certifyInternal at h
    split at h
    · rename_i a;exact certify_leaf v a
    · split at h
      · rename_i a
        split at h
        · contradiction
        · rename_i Q mv
          exact internal_unary a.2 a.1 mv (certifyInternal_sound n (raw_call_valid v mv) h)
      · contradiction


theorem certifyInternal_step : ∀ n {P : Pat},certifyInternal n P=true→certifyInternal (n+1) P=true
  | 0,P,h=>by
    change (noMOK P || wideOK (P.drop 2))=true at h
    simp [certifyInternal,h]
  | n+1,P,h=>by
    simp only [certifyInternal] at h ⊢
    split_ifs at h ⊢
    · rfl
    · cases e : rawStep P 0 with
      | none => simp [e] at h
      | some Q =>
        change certifyInternal (n+1) Q=true
        exact certifyInternal_step n (show certifyInternal n Q=true by simpa only [e] using h)

theorem certifyInternal_mono {P : Pat} {n m : ℕ} (h : certifyInternal n P=true) (le : n≤m) :
    certifyInternal m P=true := by
  induction le with
  | refl => exact h
  | step _ ih => exact certifyInternal_step _ ih

#print axioms certifyInternal_mono
#print axioms wide_internal
#print axioms internal_unary
#print axioms certifyInternal_sound
end LogicUnity.CrossRepo.DotCrossRootLowCut

