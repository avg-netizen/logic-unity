import LogicUnity.CrossRepo.DotCrossRootInternalComposeTree
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootInternalCompose
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawPersistentPrefix RawStablePrefixAccess
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem canonical_prefix_reached_internal {P : Pat} {x : O} (h : HasRankRaw P x) :
    ∀ {D U : Pat},P=base++D→Valid P→InternalTree (base++D)→Valid U→¬Clear P→
      Ranked (inflate U D)→Reaches (inflate U D) (canonical U) := by
  induction h with
  | @zero P cl =>
    intro D U eq v w u no _
    subst P
    have l := zero_len cl
    have e : D=[] := List.length_eq_zero_iff.mp (by simpa only [base,List.length_append,List.length_cons,List.length_nil,Nat.add_eq_left] using l)
    subst D
    exact (no ((noMOK_iff _ v).mp (by decide))).elim
  | @del P x cl rk ih =>
    intro D U eq v w u no r
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.del) cl
    have m : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne m
    rw [seam,if_neg (by rw [cl];decide)] at step
    have p := flags_nonM v (by rw [cl];decide) m
    have vc := raw_call_valid v m
    have no' : ¬Clear (base++D).dropLast := fun c=>no ((noMOK_iff _ v).mp
      (p.trans ((noMOK_iff _ vc).mpr c)))
    exact (Reaches.call ⟨0,step⟩).trans (ih (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r))
  | @succ P x cl rk ih =>
    intro D U eq v w u no r
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.successor) cl
    have m : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne m
    rw [seam,if_neg (by rw [cl];decide)] at step
    have p := flags_nonM v (by rw [cl];decide) m
    have vc := raw_call_valid v m
    have no' : ¬Clear (base++D).dropLast := fun c=>no ((noMOK_iff _ v).mp
      (p.trans ((noMOK_iff _ vc).mpr c)))
    exact (Reaches.call ⟨0,step⟩).trans (ih (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r))
  | @trans P Q x cl mv rk ih =>
    intro D U eq v w u no r
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.M) cl
    have m : rawStep (base++D) 0=some Q := by simp [rawStep,cl,mv]
    obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne m
    rw [seam,if_pos cl] at step
    have st := (show M (inflate U D)=some (inflate (canonical U) E) from by
      simpa only [rawStep,k,cl,if_true] using step)
    have vc := raw_call_valid (inflate_valid u v) step
    have pc := RawStableSweep.M_stabilizes (inflate_valid u v) st
    have rc := (Reaches.call ⟨0,step⟩).ranked r
    have uc := completes_valid (canonical_path U) u
    have pre := complete_prefix_reached vc pc rc uc.base_len (show (canonical U).length≤(inflate (canonical U) E).length by simp [inflate])
    have e' : (inflate (canonical U) E).take (canonical U).length=canonical U := by simp [inflate]
    exact (Reaches.call ⟨0,step⟩).trans (Eq.mp (congrArg (fun K=>Reaches (inflate (canonical U) E) K) e') pre)
  | @lim P f q cl mv rk ih =>
    intro D U eq v w u no r
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.limit) cl
    have m : rawStep (base++D) 0=some (q 0) := by simp [rawStep,cl,mv 0]
    obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne m
    rw [seam,if_neg (by rw [cl];decide)] at step
    have p := flags_nonM v (by rw [cl];decide) m
    have vc := raw_call_valid v m
    have no' : ¬Clear (q 0) := fun c=>no ((noMOK_iff _ v).mp
      (p.trans ((noMOK_iff _ vc).mpr c)))
    exact (Reaches.call ⟨0,step⟩).trans (ih 0 (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r))


theorem prefixFor_reached {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (w : InternalTree (base++D)) (r : Ranked (inflate U D)) :
    Reaches (inflate U D) (prefixFor U D) := by
  by_cases cl : Clear (base++D)
  · have e : prefixFor U D=U := by simp [prefixFor,(noMOK_iff _ v).mpr cl]
    exact e.symm ▸ clear_context_reach u v cl
  · obtain ⟨x,hr⟩ := erase_internal u v w r
    have e : prefixFor U D=canonical U := by
      have n : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
      simp [prefixFor,n]
    exact e.symm ▸ canonical_prefix_reached_internal hr rfl v w u cl r

/-- Exact semantic compositional criterion on ranked inputs.
Only the actually chosen prefix must itself have an internal call
tree. This avoids requiring unused raw or completed prefixes. -/
theorem internal_tree_inflate_iff {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (r : Ranked (inflate U D)) :
    InternalTree (inflate U D)↔InternalTree (base++D) ∧ InternalTree (prefixFor U D) := by
  constructor
  · intro w
    have q := internal_tree_erase u v w
    exact ⟨q,internal_descends w (prefixFor_reached u v q r)⟩
  · rintro ⟨w,p⟩
    exact internal_tree_inflate u v w p

#print axioms canonical_prefix_reached_internal
#print axioms prefixFor_reached
#print axioms internal_tree_inflate_iff
end LogicUnity.CrossRepo.DotCrossRootInternalCompose
