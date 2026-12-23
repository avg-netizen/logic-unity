import LogicUnity.CrossRepo.DotCrossRootLowCutInternal
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowCut
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawPersistentPrefix RawStablePrefixAccess
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem internal_lift {U D Q : Pat} (u : Valid U) (v : Valid (base++D))
    (w : InternalTree (base++D)) (ne : D≠[]) {m : ℕ} (h : rawStep (base++D) m=some Q) :
    ∃ E,Q=base++E ∧ InternalTree (base++E) ∧
      Raw.case (inflate U D)=Raw.case (base++D) ∧
      rawStep (inflate U D) m=some (inflate (seam (base++D) U) E) := by
  obtain ⟨E,e,k,t⟩ := internal_step_any u v (w _ (.refl _)) h
  exact ⟨E,e,e ▸ internal_descends w (Reaches.call ⟨m,h⟩),k,t⟩

theorem rank_context_internal {P : Pat} {x : O} (h : HasRankRaw P x) :
    ∀ {D U : Pat} {a : O},P=base++D→Valid P→InternalTree (base++D)→Valid U→
      HasRankRaw (prefixFor U D) a→HasRankRaw (inflate U D) (a+x) := by
  induction h with
  | @zero P cl =>
    intro D U a eq v w u ru
    subst P
    have l := zero_len cl
    have e : D=[] := List.length_eq_zero_iff.mp (by simpa only [base,List.length_append,List.length_cons,List.length_nil,Nat.add_eq_left] using l)
    subst D
    simpa [inflate,Lift,prefixFor,show noMOK base=true by decide] using ru
  | @del P x cl rk ih =>
    intro D U a eq v w u ru
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.del) cl
    have m : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne m
    rw [seam,if_neg (by rw [cl];decide),rawStep,k,cl] at step
    have q := Option.some.inj step
    have p := prefixFor_nonM (U:=U) v (by rw [cl];decide) (e ▸ m)
    exact .del (k.trans cl) (q.symm ▸ ih e (raw_call_valid v m) iw u (p ▸ ru))
  | @succ P x cl rk ih =>
    intro D U a eq v w u ru
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.successor) cl
    have m : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne m
    rw [seam,if_neg (by rw [cl];decide),rawStep,k,cl] at step
    have q := Option.some.inj step
    have p := prefixFor_nonM (U:=U) v (by rw [cl];decide) (e ▸ m)
    rw [←add_assoc]
    exact .succ (k.trans cl) (q.symm ▸ ih e (raw_call_valid v m) iw u (p ▸ ru))
  | @trans P Q x cl mv rk ih =>
    intro D U a eq v w u ru
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.M) cl
    have m : rawStep (base++D) 0=some Q := by simp [rawStep,cl,mv]
    obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne m
    rw [seam,if_pos cl,rawStep,k,cl] at step
    have p := prefixFor_M (U:=U) v cl
    have q := prefixFor_stable (canonical_stable u) E
    have uc := completes_valid (canonical_path U) u
    exact .trans (k.trans cl) step (ih e (raw_call_valid v m) iw uc (q.symm ▸ (p ▸ ru)))
  | @lim P f q cl mv rk ih =>
    intro D U a eq v w u ru
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.limit) cl
    have ms (n : ℕ) : rawStep (base++D) n=some (q n) := by simp [rawStep,cl,mv n]
    obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne (ms 0)
    have ex (n : ℕ) : ∃ E,Raw.E (inflate U D) (n+1)=some (inflate U E) ∧
        HasRankRaw (inflate U E) (a+f n) := by
      obtain ⟨E,e,iw,k,step⟩ := internal_lift u v w ne (ms n)
      rw [seam,if_neg (by rw [cl];decide),rawStep,k,cl] at step
      have p := prefixFor_nonM (U:=U) v (by rw [cl];decide) (e ▸ ms n)
      exact ⟨E,step,ih n e (raw_call_valid v (ms n)) iw u (p ▸ ru)⟩
    choose E step rank using ex
    rw [Ordinal.add_iSup]
    exact .lim _ _ (k.trans cl) step rank

theorem erase_internal {U D : Pat} (u : Valid U) (v : Valid (base++D)) (w : InternalTree (base++D))
    (r : Ranked (inflate U D)) : Ranked (base++D) := by
  have acc := (ranked_iff_acc (inflate_valid u v)).mp r
  suffices ∀ P, Acc (StepR rawStep) P → ∀ U D, P=inflate U D →
      Valid U → Valid (base++D) → InternalTree (base++D) → Acc (StepR rawStep) (base++D) from
    (ranked_iff_acc v).mpr (this _ acc _ _ rfl u v w)
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro U D eq u v w
    apply Acc.intro
    intro Q step
    obtain ⟨m,h⟩ := step
    have ne : D≠[] := by
      rintro rfl
      change rawStep base m=some Q at h
      simp [rawStep,show Raw.case base=.zero by decide] at h
    obtain ⟨E,e,ei,k,t⟩ := internal_lift u v w ne h
    subst Q
    have vs : Valid (seam (base++D) U) := by
      unfold seam;split
      · exact completes_valid (canonical_path U) u
      · exact u
    exact ih _ ⟨m,eq.symm ▸ t⟩ _ _ rfl vs (raw_call_valid v h) ei

/-- A non-Clear isolated-on-this-seam body cannot avoid its first M.
Any ranked inflation therefore supplies a ranked canonical prefix. -/
theorem canonical_prefix_ranked_internal {P : Pat} {x : O} (h : HasRankRaw P x) :
    ∀ {D U : Pat},P=base++D→Valid P→InternalTree (base++D)→Valid U→¬Clear P→
      Ranked (inflate U D)→Ranked (canonical U) := by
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
    exact ih (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r)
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
    exact ih (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r)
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
    exact (e' ▸ pre).ranked rc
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
    exact ih 0 (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r)


theorem sum_parts_internal {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (w : InternalTree (base++D)) {x : O} (h : HasRankRaw (inflate U D) x) :
    ∃ a b,HasRankRaw (prefixFor U D) a ∧ HasRankRaw (base++D) b ∧ x=a+b := by
  obtain ⟨b,q⟩ := erase_internal u v w ⟨x,h⟩
  by_cases cl : Clear (base++D)
  · exact sum_parts_new u v (.inl cl) h
  · obtain ⟨a,p⟩ := canonical_prefix_ranked_internal q rfl v w u cl ⟨x,h⟩
    have eq : prefixFor U D=canonical U := by
      have no : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
      simp [prefixFor,no]
    exact ⟨a,b,eq.symm ▸ p,q,hasRankRaw_unique h (rank_context_internal q rfl v w u (eq.symm ▸ p))⟩

theorem sum_ranked_internal_iff {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (w : InternalTree (base++D)) :
    Ranked (inflate U D) ↔ Ranked (prefixFor U D) ∧ Ranked (base++D) := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨a,b,p,q,e⟩ := sum_parts_internal u v w h
    exact ⟨⟨a,p⟩,⟨b,q⟩⟩
  · rintro ⟨⟨a,p⟩,⟨b,q⟩⟩
    exact ⟨_,rank_context_internal q rfl v w u p⟩

#print axioms sum_ranked_internal_iff
#print axioms rank_context_internal
#print axioms erase_internal
#print axioms canonical_prefix_ranked_internal
end LogicUnity.CrossRepo.DotCrossRootLowCut
