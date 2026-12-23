import LogicUnity.CrossRepo.DotCrossRootWideSumCompiler
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSumDecomp
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawStablePrefixAccess
open RoadCrossRoot RoadCrossRoot.Joint RoadCrossRoot.Calc RoadCrossRoot.Walk
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaRepeat
open DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootWideSumCompiler DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem canonical_prefix_paid_wide {P : Pat} {x : O} (h : HasRankRaw P x) :
    ∀ {D U : Pat},P=base++D→Valid P→WideBody D→Valid U→¬Clear P→
      Ranked (inflate U D)→∃ Q m,rawStep (inflate U D) m=some Q ∧ Reaches Q (canonical U) := by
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
    obtain ⟨R,n,run,path⟩ := ih (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r)
    exact ⟨inflate U E,0,step,(Reaches.call ⟨n,run⟩).trans path⟩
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
    obtain ⟨R,n,run,path⟩ := ih (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r)
    exact ⟨inflate U E,0,step,(Reaches.call ⟨n,run⟩).trans path⟩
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
    rw [e'] at pre
    exact ⟨inflate (canonical U) E,0,step,pre⟩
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
    obtain ⟨R,n,run,path⟩ := ih 0 (D:=E) (U:=U) e vc iw u no' ((Reaches.call ⟨0,step⟩).ranked r)
    exact ⟨inflate U E,0,step,(Reaches.call ⟨n,run⟩).trans path⟩


theorem sum_paid_prefix {U D : Pat} (u : Valid U) (v : Valid (base++D)) (w : SumBody D)
    (ne : D≠[]) (r : Ranked (inflate U D)) :
    ∃ Q m,rawStep (inflate U D) m=some Q ∧ Reaches Q (prefixFor U D) := by
  by_cases cl : Clear (base++D)
  · have e : prefixFor U D=U := by simp [prefixFor,(noMOK_iff _ v).mpr cl]
    rw [e]
    exact sum_strict ne (clear_context_reach u v cl)
  · have wide := w.resolve_left cl
    obtain ⟨x,h⟩ := erase_wide u v wide r
    have e : prefixFor U D=canonical U := by
      have n : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
      simp [prefixFor,n]
    rw [e]
    exact canonical_prefix_paid_wide h rfl v wide u cl r

theorem sum_lift {U D Q : Pat} (u : Valid U) (v : Valid (base++D))
    (w : SumBody D) {m : ℕ} (h : rawStep (base++D) m=some Q) :
    ∃ E U',Q=base++E ∧ SumBody E ∧ Valid U' ∧
      rawStep (inflate U D) m=some (inflate U' E) := by
  rcases w with cl|wide
  · obtain ⟨E,e,c,k,t⟩ := clear_step_any u v cl h
    exact ⟨E,U,e,.inl c,u,t⟩
  · have ne : D≠[] := by rintro rfl;change rawStep base m=some Q at h;simp [rawStep,show Raw.case base=.zero by decide] at h
    obtain ⟨E,e,w,t⟩ := wide_lift u v wide ne h
    have q : Valid (seam (base++D) U) := by
      unfold seam
      split
      · exact completes_valid (canonical_path U) u
      · exact u
    exact ⟨E,_,e,.inr w,q,t⟩

/-- Suffix call height is bounded by full tape height even when a
successful M switches the prefix to its canonical completion. -/
theorem tall_sum_body {D : Pat} (k : Acc (StepR rawStep) (base++D)) :
    ∀ U,Valid U→Valid (base++D)→SumBody D→∀ h : Acc (StepR rawStep) (inflate U D),
      tall k≤tall h := by
  generalize eP : base++D=P at k
  induction k generalizing D with
  | intro P hP ih =>
    subst eP
    intro U u v w h
    unfold tall
    rw [Acc.rank_eq (Acc.intro _ hP)]
    apply Ordinal.iSup_le
    rintro ⟨Q,m,e⟩
    obtain ⟨E,U',rfl,good,u',t⟩ := sum_lift u v w e
    exact Order.succ_le_of_lt ((ih _ ⟨m,e⟩ rfl U' u' (raw_call_valid v e) good
      (h.inv ⟨m,t⟩)).trans_lt (Acc.rank_lt_of_rel h ⟨m,t⟩))

theorem two_call {D : Pat} (v : Valid (base++D)) (pos : 0<D.length) :
    rawStep (omegaPointer D) 0=some (inflate (base++D) D) := by
  have e := omega_expand v pos 0
  have eq : rep D (2^(0+1))=inflate (base++D) D := by rw [show 2^(0+1)=1+1 by decide,rep_step,rep_one]
  rw [rawStep,show case (omegaPointer D)=.limit from case_node D 3 _,e,eq]

/-- Recursion on the enlarged parts terminates on every valid ranked
tape. Both enlarged sum and omega parts genuinely descend: body
height cannot increase; a chosen prefix is actually reached;
an omega body is already bounded by the height of its first child. -/
theorem parts_induction_wide {C : Pat→Prop}
    (step : ∀ P,Valid P→Ranked P→(∀ Q,Unary P Q→C Q)→
      (∀ U D,P=inflate U D→D≠[]→2<U.length→Valid U→Valid (base++D)→SumBody D→
        C (prefixFor U D) ∧ C (base++D))→
      (∀ D,P=omegaPointer D→Valid (base++D)→WideBody D→0<D.length→
        C (base++D) ∧ (¬Clear (base++D)→C (canonical (base++D))))→C P)
    {P : Pat} (v : Valid P) (r : Ranked P) : C P := by
  suffices main : ∀ (a : O) (n : ℕ) (P : Pat) (_ : Valid P) (h : Acc (StepR rawStep) P),
      tall h=a→P.length=n→C P from
    main _ _ P v ((ranked_iff_acc v).mp r) rfl rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
  rintro P v h rfl rfl
  have rk := (ranked_iff_acc v).mpr h
  refine step P v rk ?_ ?_ ?_
  · intro Q w
    obtain ⟨k,l⟩ := tall_child h (unary_step w) (.refl _)
    exact iha _ l _ Q (raw_call_valid v (unary_step w)) k rfl rfl
  · rintro U D rfl dn two vU vD d
    obtain ⟨p,q⟩ := (sum_ranked_new_iff vU vD d).mp rk
    refine ⟨?_,?_⟩
    · obtain ⟨Q,m,e,path⟩ := sum_paid_prefix vU vD d dn rk
      obtain ⟨k,l⟩ := tall_child h e path
      exact iha _ l _ _ (prefixFor_valid U D vU) k rfl rfl
    · have k := (ranked_iff_acc vD).mp q
      rcases (tall_sum_body k U vU vD d h).lt_or_eq with lt|eq
      · exact iha _ lt _ _ vD k rfl rfl
      · refine ihn _ ?_ _ vD k eq rfl
        simp only [inflate,Lift,List.length_append,List.length_map]
        exact Nat.add_lt_add_right two _
  · rintro D rfl vd wide pos
    have mv := two_call vd pos
    have h2 := h.inv ⟨0,mv⟩
    have k := (ranked_iff_acc vd).mp (erase_wide vd vd wide ((Reaches.call ⟨0,mv⟩).ranked rk))
    have l := (tall_sum_body k _ vd vd (.inr wide) h2).trans_lt (Acc.rank_lt_of_rel h ⟨0,mv⟩)
    refine ⟨iha _ l _ _ vd k rfl rfl,?_⟩
    intro cl
    obtain ⟨x,r⟩ := (ranked_iff_acc vd).mpr k
    obtain ⟨Q,m,e,path⟩ := canonical_prefix_paid_wide r rfl vd wide vd cl
      ((Reaches.call ⟨0,mv⟩).ranked rk)
    obtain ⟨h',p⟩ := tall_child h mv ((Reaches.call ⟨m,e⟩).trans path)
    exact iha _ p _ _ (completes_valid (canonical_path _) vd) h' rfl rfl

#print axioms canonical_prefix_paid_wide
#print axioms tall_sum_body
#print axioms parts_induction_wide
end LogicUnity.CrossRepo.DotCrossRootWideSumDecomp

namespace LogicUnity.CrossRepo.DotCrossRootWideSumDecomp
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawStablePrefixAccess
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Joint RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaRepeat DotCrossRootWideSeam
open DotCrossRootWideSum DotCrossRootWideSumCompiler DotCrossRootJunkWord
open scoped Ordinal

/-- Actual parts encountered by the generalized recursion, including
the completed prefix/suffix when a first M requires it. -/
inductive Edge : Pat→Pat→Prop
  | unary {P Q} : Unary P Q→Edge P Q
  | left {U D} : Valid U→Valid (base++D)→SumBody D→Edge (inflate U D) (prefixFor U D)
  | right {U D} : Valid U→Valid (base++D)→SumBody D→Edge (inflate U D) (base++D)
  | body {D} : Valid (base++D)→WideBody D→0<D.length→Edge (omegaPointer D) (base++D)
  | canonical {D} : Valid (base++D)→WideBody D→0<D.length→¬Clear (base++D)→
      Edge (omegaPointer D) (canonical (base++D))

abbrev NewPart := ReflTransGen Edge

theorem Edge.low {P Q : Pat} (e : Edge P Q) (vp : Valid P) (l : Low P) : Valid Q∧Low Q := by
  cases e with
  | unary w => exact ⟨raw_call_valid vp (unary_step w),low_closed.unary vp w l⟩
  | left u v w => exact ⟨prefixFor_valid _ _ u,(sum_parts_low_new u v w l).1⟩
  | right u v w => exact ⟨v,(sum_parts_low_new u v w l).2⟩
  | body v w pos => exact ⟨v,(DotCrossRootWideSeamCompiler.omega_parts_low v w pos l).1⟩
  | canonical v w pos cl => exact ⟨completes_valid (canonical_path _) v,
      (DotCrossRootWideSeamCompiler.omega_parts_low v w pos l).2 cl⟩

theorem NewPart.low {P Q : Pat} (p : NewPart P Q) (v : Valid P) (l : Low P) : Valid Q∧Low Q := by
  induction p with
  | refl => exact ⟨v,l⟩
  | tail _ e ih => exact e.low ih.1 ih.2

/-- A genuinely irreducible limit after both extended constructors
have been allowed. -/
structure NewPrime (P : Pat) : Prop where
  valid : Valid P
  limit : Raw.case P=.limit
  outside : ¬CompositeInput P
  sum : ∀ U D,P=inflate U D→D≠[]→2<U.length→Valid U→Valid (base++D)→¬SumBody D
  omega : ∀ D,P=omegaPointer D→Valid (base++D)→0<D.length→¬WideBody D

abbrev RecursiveInput (K : Pat→Prop) (P : Pat) : Prop := ∃ d,JointInput (SumLevel K d) P

theorem sumLevel_mono {K : Pat→Prop} {d e : ℕ} (l : d≤e) :
    ∀ P,SumLevel K d P→SumLevel K e P := by
  intro P h
  induction e with
  | zero =>
    obtain rfl : d=0 := Nat.eq_zero_of_le_zero l
    exact h
  | succ e ih =>
    rcases eq_or_lt_of_le l with eq|lt
    · subst d;exact h
    · exact .inl (ih (Nat.le_of_lt_succ lt))

theorem promote {K : Pat→Prop} {d e : ℕ} {P : Pat} (l : d≤e) (h : JointInput (SumLevel K d) P) :
    JointInput (SumLevel K e) P := h.mono (sumLevel_mono l)

theorem recursive_sum {K : Pat→Prop} {U D : Pat} (u : Valid U) (v : Valid (base++D))
    (w : SumBody D) (lo : 2<U.length) (pos : 0<D.length)
    (p : RecursiveInput K (prefixFor U D)) (q : RecursiveInput K (base++D)) :
    RecursiveInput K (inflate U D) := by
  obtain ⟨d,p⟩ := p
  obtain ⟨e,q⟩ := q
  exact ⟨max d e+1,.extra (inflate_valid u v) (.inr (.inr ⟨U,D,rfl,u,v,w,lo,pos,
    promote (le_max_left ..) p,promote (le_max_right ..) q⟩))⟩

theorem recursive_omega {K : Pat→Prop} {D : Pat} (v : Valid (base++D)) (w : WideBody D)
    (pos : 0<D.length) (p : RecursiveInput K (base++D))
    (q : ¬Clear (base++D)→RecursiveInput K (canonical (base++D))) :
    RecursiveInput K (omegaPointer D) := by
  obtain ⟨d,p⟩ := p
  by_cases cl : Clear (base++D)
  · exact ⟨d+1,.extra (omega_valid v pos) (.inr (.inl ⟨D,rfl,v,w,pos,p,fun h=>(h cl).elim⟩))⟩
  · obtain ⟨e,q⟩ := q cl
    exact ⟨max d e+1,.extra (omega_valid v pos) (.inr (.inl ⟨D,rfl,v,w,pos,
      promote (le_max_left ..) p,fun _=>promote (le_max_right ..) q⟩))⟩

/-- No fixed-depth guess is needed for a ranked tape: the widened
parts recursion terminates at composite inputs or new primes. -/
theorem recursive_of_primes {K : Pat→Prop} {P : Pat} (v : Valid P) (r : Ranked P)
    (h : ∀ Q,NewPart P Q→NewPrime Q→K Q) : RecursiveInput K P := by
  revert h
  refine parts_induction_wide (C:=fun P=>(∀ Q,NewPart P Q→NewPrime Q→K Q)→RecursiveInput K P) ?_ v r
  intro P v r one two three h
  have go : ∀ Q,Unary P Q→RecursiveInput K P := by
    intro Q w
    obtain ⟨d,q⟩ := one Q w (fun R p=>h R ((ReflTransGen.single (Edge.unary w)).trans p))
    exact ⟨d,.back q v w⟩
  cases c : Raw.case P with
  | zero =>
    have le := zero_len c
    have e : P=base := (v.starts.eq_of_length (by simp [base,le])).symm
    exact ⟨0,e.symm ▸ JointInput.pure (valid_iff_syntax.mpr (by decide)) base_pure⟩
  | del => exact go P.dropLast (.inl ⟨c,rfl⟩)
  | successor => exact go P.dropLast (.inr (.inr ⟨c,rfl⟩))
  | M =>
    obtain ⟨x,r⟩ := r
    cases r with
    | trans k m _ => exact go _ (.inr (.inl ⟨c,m⟩))
    | zero k => rw [c] at k;contradiction
    | del k _ => rw [c] at k;contradiction
    | succ k _ => rw [c] at k;contradiction
    | lim _ _ k _ _ => rw [c] at k;contradiction
  | limit =>
    by_cases ci : CompositeInput P
    · exact ⟨0,of_composite ci⟩
    by_cases add : ∃ U D,P=inflate U D∧D≠[]∧2<U.length∧Valid U∧Valid (base++D)∧SumBody D
    · obtain ⟨U,D,rfl,ne,lo,u,v,w⟩ := add
      obtain ⟨p,q⟩ := two U D rfl ne lo u v w
      exact recursive_sum u v w lo (List.length_pos_iff.mpr ne)
        (p fun R e=>h R ((ReflTransGen.single (Edge.left u v w)).trans e))
        (q fun R e=>h R ((ReflTransGen.single (Edge.right u v w)).trans e))
    by_cases om : ∃ D,P=omegaPointer D∧Valid (base++D)∧0<D.length∧WideBody D
    · obtain ⟨D,rfl,v,pos,w⟩ := om
      obtain ⟨p,q⟩ := three D rfl v w pos
      exact recursive_omega v w pos
        (p fun R e=>h R ((ReflTransGen.single (Edge.body v w pos)).trans e))
        (fun cl=>q cl fun R e=>h R ((ReflTransGen.single (Edge.canonical v w pos cl)).trans e))
    exact ⟨0,.extra v (h P .refl ⟨v,c,ci,
      fun U D e ne lo v w d=>add ⟨U,D,e,ne,lo,v,w,d⟩,
      fun D e v p w=>om ⟨D,e,v,p,w⟩⟩)⟩

theorem new_prime_part {K : Pat→Prop} {P : Pat} (v : Valid P) (r : Ranked P)
    (h : ¬RecursiveInput K P) :
    ∃ Q,NewPart P Q∧NewPrime Q∧¬K Q := by
  by_contra no
  exact h (recursive_of_primes v r fun Q p q=>by_contra fun k=>no ⟨Q,p,q,k⟩)

/-- The new solver is complete on every tape below the chain height
as soon as the strictly smaller new-prime problem is solved. -/
theorem translator_of_new_primes {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>NewPrime P ∧ Low P) g)
    {P : Pat} {x : Ordinal.{0}} (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameSumWith g f P=some i ∧ denotesE epsStep i x := by
  have lo : Low P := ⟨x,t.2⟩
  obtain ⟨d,h⟩ := recursive_of_primes (K:=fun P=>NewPrime P∧Low P) t.1 ⟨x,t.2.1⟩
    fun Q p q=>⟨q,(p.low t.1 lo).2⟩
  exact nameSumWith_total sd (fun ⟨_,_,h⟩=>st h) h t

#print axioms NewPart.low
#print axioms recursive_of_primes
#print axioms new_prime_part
#print axioms translator_of_new_primes
end LogicUnity.CrossRepo.DotCrossRootWideSumDecomp

namespace LogicUnity.CrossRepo.DotCrossRootWideSumDecomp
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Joint RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose
open DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootWideSumCompiler DotCrossRootJunkWord
open scoped Ordinal

theorem NewPrime.old {P : Pat} (h : NewPrime P) : Prime P where
  valid := h.valid
  limit := h.limit
  outside := h.outside
  sum := fun U D e ne lo vu _ vd i=>h.sum U D e ne lo vu vd (.inr (wide_isolated vd i))
  omega := by
    intro D e s d
    have v := e ▸ h.valid
    obtain ⟨vd,pos⟩ := omega_body v
    exact h.omega D e vd pos (wide_isolated vd d)

theorem wide_image_from_cut {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (h : 3≤cutLo r) :
    3≤r.1.getD r.2 0 := by
  have fit := v.step_fits
  have st := v.step
  unfold StepAllowed at st
  have p : r.1.length-(r.2+2)≤r.2 := by omega
  exact h.trans (ordered_getD v.increasing p (by omega))

/-- All the remaining unsafe row shapes are genuine nonnative
headers with a low cut or a head-2 move. The high first-image
condition is automatic from the valid width equation. -/
theorem unsafe_row {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (lo : 3 ≤ i)
    (h : ¬WideRow r) :
    (r≠nodeRow 0 i ∧ ¬∃ a,3≤a ∧ r=nodeRow a i) ∧
      (cutLo r<3 ∨ r.1.headD 0=2) := by
  have notActive : ¬WideActive r := fun p=>h (.active p)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e;apply h
    rw [e]
    exact .root (z:=[i,i+1]) rfl (by intro x m;simp at m;omega)
  · rintro ⟨a,ha,e⟩
    apply h
    rw [e,nodeRow,if_neg (by omega : a≠0)]
    exact .node (z:=[a,i,i+1]) rfl (by intro x m;simp at m;omega)
  · by_cases p : 3≤cutLo r
    · apply Or.inr
      by_contra k
      exact notActive ⟨p,wide_image_from_cut v p,k⟩
    · exact Or.inl (lt_of_not_ge p)

theorem unsafe_body {D : Pat} (v : Valid (base++D)) (h : ¬WideBody D) :
    ∃ r∈D,(r≠nodeRow 0 (fromEnd r.1 2) ∧ ¬∃ a,3≤a ∧ r=nodeRow a (fromEnd r.1 2)) ∧
      (cutLo r<3 ∨ r.1.headD 0=2) := by
  classical
  by_contra n
  apply h
  intro r m
  obtain ⟨k,kf,e⟩ := List.getElem_of_mem m
  have vr := v.rows (base.length+k) (by simp [kf])
  simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,e] at vr
  by_contra bad
  have p := unsafe_row vr (by simp [base]) bad
  exact n ⟨r,m,by rwa [vr.own]⟩

theorem omega_clear_of_body {D : Pat} (v : Valid (base++D)) (pos : 0<D.length) (h : Clear (base++D)) :
    Clear (omegaPointer D) := by
  apply (clear_iff_prefixNonM (omega_valid v pos)).mpr
  apply DotCrossRootUnstableOmegaSimple.prefixNonM_append_last (Q:=base++D)
  · unfold omegaPointer;rw [List.dropLast_concat]
  · exact (clear_iff_prefixNonM v).mp h
  · rw [show Raw.case (omegaPointer D)=.limit from case_node D 3 _];decide

theorem residual_wide {P : Pat} (v : Valid P) (r : Ranked P)
    (h : ¬RecursiveInput WideG P) :
    ∃ Q,NewPart P Q ∧ NewPrime Q ∧ (∃ R,Reaches Q R ∧ Raw.case R=.M) ∧
      ((∃ R,Reaches Q R ∧ Raw.case R=.del) ∨
        (∃ D,Q=omegaPointer (nodeRow 0 3::D) ∧ ¬WideBody (nodeRow 0 3::D) ∧
          ¬Clear (base++nodeRow 0 3::D)) ∨
        ∃ U S,Q=stem++closeAt U S) := by
  obtain ⟨Q,part,prime,notwide⟩ := new_prime_part v r h
  have rr : Ranked Q := by
    -- Along every new part, ranks and validity follow from the exact parts laws.
    clear prime notwide
    induction part with
    | refl => exact r
    | tail path e ih =>
      cases e with
      | unary w => exact (Reaches.call ⟨0,unary_step w⟩).ranked ih
      | left u v w => exact ((sum_ranked_new_iff u v w).mp ih).1
      | right u v w => exact ((sum_ranked_new_iff u v w).mp ih).2
      | body v w pos => exact ((omega_ranked_wide_iff v w pos).mp ih).1
      | canonical v w pos cl => exact ((omega_ranked_wide_iff v w pos).mp ih).2 cl
  have no : ¬Clear Q := fun c=>notwide (.inr (.inl c))
  have ex : ∃ R,Reaches Q R ∧ Raw.case R=.M := by
    by_contra n
    exact no fun R p e=>n ⟨R,p,e⟩
  refine ⟨Q,part,prime,ex,?_⟩
  rcases prime.old.shape rr with h|⟨D,e,old⟩|h
  · exact .inl h
  · have vd := (omega_body (e ▸ prime.valid)).1
    have pos := (omega_body (e ▸ prime.valid)).2
    exact .inr (.inl ⟨D,e,prime.omega _ e vd pos,fun h=>no (e.symm ▸ omega_clear_of_body vd pos h)⟩)
  · exact .inr (.inr h)

#print axioms NewPrime.old
#print axioms unsafe_row
#print axioms unsafe_body
#print axioms residual_wide
end LogicUnity.CrossRepo.DotCrossRootWideSumDecomp
