import LogicUnity.CrossRepo.DotCrossRootWideSeamContext
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawPersistentPrefix RawStablePrefixAccess
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem wide_lift {U D Q : Pat} (u : Valid U) (v : Valid (base++D)) (w : WideBody D)
    (ne : D≠[]) {m : ℕ} (h : rawStep (base++D) m=some Q) :
    ∃ E,Q=base++E ∧ WideBody E ∧
      rawStep (inflate U D) m=some (inflate (seam (base++D) U) E) := by
  obtain ⟨out,e,f,ok⟩ := context_step_wide u v w ne m
  rw [h] at e
  obtain ⟨X,x,r⟩ := Option.map_eq_some_iff.mp e.symm
  exact ⟨X,r.symm,ok X x,by simpa [x] using f⟩

theorem zero_len {P : Pat} (cl : Raw.case P=.zero) : P.length=2 := by
  by_contra ne
  simp only [Raw.case,if_neg ne] at cl
  split at cl
  · contradiction
  unfold Raw.kind at cl
  rw [if_neg ne] at cl
  split at cl <;> try contradiction
  split at cl <;> try contradiction
  split at cl <;> contradiction

theorem flags_nonM {P Q : Pat} (v : Valid P) (nonM : Raw.case P≠.M)
    {m : ℕ} (h : rawStep P m=some Q) : noMOK P=noMOK Q := by
  have vq := raw_call_valid v h
  have eq : Clear P↔Clear Q := by
    constructor
    · intro H; exact clear_descends H ⟨m,h⟩
    · intro H
      apply (clear_iff_prefixNonM v).mpr
      have pr : P.dropLast<+:Q := by
        cases cl : Raw.case P with
        | zero => simp [rawStep,cl] at h
        | M => exact (nonM cl).elim
        | del =>
          have q : P.dropLast=Q := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using h).2
          rw [q]
        | successor =>
          have q : P.dropLast=Q := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using h).2
          rw [q]
        | limit =>
          exact expansion_preserves (by simpa only [rawStep,cl] using h)
      exact prefixNonM_append_last pr ((clear_iff_prefixNonM vq).mp H) nonM
  cases p : noMOK P <;> cases q : noMOK Q
  · rfl
  · exact (Bool.false_ne_true (p.symm.trans ((noMOK_iff _ v).mpr (eq.mpr ((noMOK_iff _ vq).mp q))))).elim
  · exact (Bool.false_ne_true (q.symm.trans ((noMOK_iff _ vq).mpr (eq.mp ((noMOK_iff _ v).mp p))))).elim
  · rfl

/-- The rank of an isolated-on-this-seam suffix depends on exactly
one context: the raw prefix for Clear bodies, the canonical prefix
otherwise. The finite test is already verified equivalent to
the semantic property. -/
def prefixFor (U D : Pat) : Pat := if noMOK (base++D) then U else canonical U

theorem prefixFor_stable {U : Pat} (st : Stable U) (D : Pat) :
    prefixFor U D=U := by
  unfold prefixFor
  split
  · rfl
  · exact (stable_fixed st (canonical_path U)).symm

theorem prefixFor_nonM {U D E : Pat} (v : Valid (base++D)) (no : Raw.case (base++D)≠.M)
    {m : ℕ} (mv : rawStep (base++D) m=some (base++E)) :
    prefixFor U D=prefixFor U E := by
  unfold prefixFor
  rw [flags_nonM v no mv]

theorem prefixFor_M {U D : Pat} (v : Valid (base++D)) (e : Raw.case (base++D)=.M) :
    prefixFor U D=canonical U := by
  have cl : ¬Clear (base++D) := fun h=>h _ (.refl _) e
  have b : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
  simp [prefixFor,b]

theorem rank_context_wide {P : Pat} {x : O} (h : HasRankRaw P x) :
    ∀ {D U : Pat} {a : O},P=base++D→Valid P→WideBody D→Valid U→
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
    obtain ⟨E,e,iw,step⟩ := wide_lift u v w ne m
    have k := same_case_wide u v w ne
    rw [seam,if_neg (by rw [cl];decide),rawStep,k,cl] at step
    have q := Option.some.inj step
    have p := prefixFor_nonM (U:=U) v (by rw [cl];decide) (e ▸ m)
    exact .del (k.trans cl) (q.symm ▸ ih e (raw_call_valid v m) iw u (p ▸ ru))
  | @succ P x cl rk ih =>
    intro D U a eq v w u ru
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.successor) cl
    have m : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e,iw,step⟩ := wide_lift u v w ne m
    have k := same_case_wide u v w ne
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
    obtain ⟨E,e,iw,step⟩ := wide_lift u v w ne m
    have k := same_case_wide u v w ne
    rw [seam,if_pos cl,rawStep,k,cl] at step
    have p := prefixFor_M (U:=U) v cl
    have q := prefixFor_stable (canonical_stable u) E
    have uc := completes_valid (canonical_path U) u
    exact .trans (k.trans cl) step (ih e (raw_call_valid v m) iw uc (q.symm ▸ (p ▸ ru)))
  | @lim P f q cl mv rk ih =>
    intro D U a eq v w u ru
    subst P
    have ne : D≠[] := by rintro rfl;exact (by decide : Raw.case (base++[] : Pat)≠.limit) cl
    have k := same_case_wide u v w ne
    have ms (n : ℕ) : rawStep (base++D) n=some (q n) := by simp [rawStep,cl,mv n]
    have ex (n : ℕ) : ∃ E,Raw.E (inflate U D) (n+1)=some (inflate U E) ∧
        HasRankRaw (inflate U E) (a+f n) := by
      obtain ⟨E,e,iw,step⟩ := wide_lift u v w ne (ms n)
      rw [seam,if_neg (by rw [cl];decide),rawStep,k,cl] at step
      have p := prefixFor_nonM (U:=U) v (by rw [cl];decide) (e ▸ ms n)
      exact ⟨E,step,ih n e (raw_call_valid v (ms n)) iw u (p ▸ ru)⟩
    choose E step rank using ex
    rw [Ordinal.add_iSup]
    exact .lim _ _ (k.trans cl) step rank

theorem erase_wide {U D : Pat} (u : Valid U) (v : Valid (base++D)) (w : WideBody D)
    (r : Ranked (inflate U D)) : Ranked (base++D) := by
  have acc := (ranked_iff_acc (inflate_valid u v)).mp r
  suffices ∀ P, Acc (StepR rawStep) P → ∀ U D, P=inflate U D →
      Valid U → Valid (base++D) → WideBody D → Acc (StepR rawStep) (base++D) from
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
    obtain ⟨E,e,ei,t⟩ := wide_lift u v w ne h
    subst Q
    have vs : Valid (seam (base++D) U) := by
      unfold seam;split
      · exact completes_valid (canonical_path U) u
      · exact u
    exact ih _ ⟨m,eq.symm ▸ t⟩ _ _ rfl vs (raw_call_valid v h) ei

/-- A non-Clear isolated-on-this-seam body cannot avoid its first M.
Any ranked inflation therefore supplies a ranked canonical prefix. -/
theorem canonical_prefix_ranked_wide {P : Pat} {x : O} (h : HasRankRaw P x) :
    ∀ {D U : Pat},P=base++D→Valid P→WideBody D→Valid U→¬Clear P→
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
    obtain ⟨E,e,iw,step⟩ := wide_lift u v w ne m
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
    obtain ⟨E,e,iw,step⟩ := wide_lift u v w ne m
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
    obtain ⟨E,e,iw,step⟩ := wide_lift u v w ne m
    rw [seam,if_pos cl] at step
    have k := same_case_wide u v w ne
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
    obtain ⟨E,e,iw,step⟩ := wide_lift u v w ne m
    rw [seam,if_neg (by rw [cl];decide)] at step
    have p := flags_nonM v (by rw [cl];decide) m
    have vc := raw_call_valid v m
    have no' : ¬Clear (q 0) := fun c=>no ((noMOK_iff _ v).mp
      (p.trans ((noMOK_iff _ vc).mpr c)))
    exact ih 0 (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r)

#print axioms flags_nonM
#print axioms rank_context_wide
#print axioms erase_wide
#print axioms canonical_prefix_ranked_wide
end LogicUnity.CrossRepo.DotCrossRootWideSeam
