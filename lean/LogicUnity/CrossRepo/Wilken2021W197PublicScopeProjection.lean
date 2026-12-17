import LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure
namespace LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor (public_kappa_terminal)
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness (scopedLength)
open LogicUnity.CrossRepo.Wilken2021W175RetainedCriticalDepth (repaired_lower_depth)
open LogicUnity.CrossRepo.Wilken2021W195TerminalDepthNormalization (virtual_principal_depth_global)
open LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure (stack_order)
open LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor (virtual_kappa_principal_global)
noncomputable section
theorem prune_local_scope {C : Block} (s : State C) :
    ∃ t : State C, t.x=s.x ∧ t.stack.refs=s.stack.refs.filter (fun b => decide (b≤s.x)) ∧
      localCountableFix t=localCountableFix s := by
  obtain ⟨r,x,L,B,I⟩ := s
  induction r generalizing x with
  | unit => exact ⟨⟨.unit,x,L,B,I⟩,rfl,rfl,rfl⟩
  | push r a ih =>
    let s : State C := ⟨.push r a,x,L,B,I⟩
    by_cases H : a≤x
    · refine ⟨s,rfl,?_,rfl⟩
      apply Eq.symm
      apply List.filter_eq_self.2
      intro b h
      exact decide_eq_true (((stack_order L).2 _ h).trans H)
    · have h : x<a := lt_of_not_ge H
      let q : State C := ⟨r,x,L.1,h.le.trans L.2.2.2.2.2,
        I.trans_eq ((Stack.shared_inf L).trans (Stack.shared_inf L.1).symm)⟩
      obtain ⟨t,X,T,V⟩ := ih x q.legal q.cap q.inside
      refine ⟨t,X,?_,V.trans ?_⟩
      · change t.stack.refs=(r.refs++[a]).filter (fun b => decide (b≤x))
        rw [List.filter_append]
        simpa [H] using T
      · exact (repaired_erase_above x s q a rfl rfl rfl h).symm

private theorem same_values_at_zero {C : Block} (s : State C) (Z : s.x=0) :
    localCountableFix s=(0,0) := by
  rw [localCountableFix,localFix_unfold]
  simp [repairedBody,first,body,selectPlan,Z,IsAddPrincipal]

theorem virtual_states_agree (x : O) :
    ∀ {C D : Block} (s : State C) (t : State D), s.x=x → t.x=x →
      s.stack=.unit → t.stack=.unit → localCountableFix s=localCountableFix t := by
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro C D s t sx tx S T
    have E : s.x=t.x := sx.trans tx.symm
    by_cases z : x=0
    · rw [same_values_at_zero s (sx.trans z),same_values_at_zero t (tx.trans z)]
    · have sn : s.x≠0 := sx ▸ z
      have tn : t.x≠0 := tx ▸ z
      by_cases P : IsAddPrincipal x
      · have sp : IsAddPrincipal s.x := sx ▸ P
        have tp : IsAddPrincipal t.x := tx ▸ P
        apply Prod.ext
        · rw [virtual_kappa_principal_global s S sp,virtual_kappa_principal_global t T tp,E]
        · have sc := s.inside.trans (infOp_lt_omega1 (s.stack.baseE s.legal) (s.stack.countable_base s.legal))
          have tc := t.inside.trans (infOp_lt_omega1 (t.stack.baseE t.legal) (t.stack.countable_base t.legal))
          rw [virtual_principal_depth_global s S sp sc,virtual_principal_depth_global t T tp tc]
          congr
      · have sp : ¬IsAddPrincipal s.x := sx ▸ P
        have tp : ¬IsAddPrincipal t.x := tx ▸ P
        let A := chosenCut s sn sp
        let B := chosenCut t tn tp
        have ag : A.g=B.g := (intrinsic_cut s sn sp).1.trans
          ((congrArg (fun z : O => ω^log ω z) E).trans (intrinsic_cut t tn tp).1.symm)
        have ad : A.d=B.d := (intrinsic_cut s sn sp).2.trans
          ((congrArg (fun z : O => z-ω^log ω z) E).trans (intrinsic_cut t tn tp).2.symm)
        obtain ⟨gl,dl⟩ := intrinsic_cut_children_lt s sn sp
        have exG := ih A.g (gl.trans_eq sx) (s.cut A.g A.gle) (t.cut B.g B.gle) rfl ag.symm S T
        have exD := ih A.d (dl.trans_eq sx) (s.cut A.d A.dle) (t.cut B.d B.dle) rfl ad.symm S T
        have U := fixed_sum (fun y h => (globalFix y (h.trans C.small)).2) s sn sp
        have V := fixed_sum (fun y h => (globalFix y (h.trans D.small)).2) t tn tp
        change localCountableFix s=((localCountableFix (s.cut A.g A.gle)).total+
          (localCountableFix (s.cut A.d A.dle)).1,(localCountableFix (s.cut A.d A.dle)).2) at U
        change localCountableFix t=((localCountableFix (t.cut B.g B.gle)).total+
          (localCountableFix (t.cut B.d B.dle)).1,(localCountableFix (t.cut B.d B.dle)).2) at V
        rw [U,V,exG,exD]

theorem virtual_state_is_global {C : Block} (s : State C) (U : s.stack=.unit) (ct : s.x < ω₁) :
    localCountableFix s=globalFix s.x ct := by
  by_cases z : s.x=0
  · rw [same_values_at_zero s z,globalFix.eq_def,dif_pos z]
  · rw [globalFix_unfold ct z]
    exact virtual_states_agree s.x s (rootState s.x ct) rfl rfl U rfl

def effectiveRefs (r : List O) (x : O) : List O :=
  r.filter (fun b => decide (b≤x ∧ b ∉ range upsilon))

theorem effective_scope_refs {r : List O} (S : Scope r) (x : O) :
    effectiveRefs r x=S.stack.refs.filter (fun b => decide (b≤x)) := by
  unfold effectiveRefs
  have E := congrArg (List.filter (fun b : O => decide (b≤x ∧ b ∉ range upsilon))) S.refs
  rw [← E]
  change (segPrefix S.block.limit S.block.width++S.stack.refs).filter _=_
  rw [List.filter_append]
  have A : (segPrefix S.block.limit S.block.width).filter
      (fun b => decide (b≤x ∧ b ∉ range upsilon))=[] := by
    apply List.filter_eq_nil_iff.2
    intro b H
    simp [(segprefix_root _ _ _ H).1]
  have B : S.stack.refs.filter (fun b => decide (b≤x ∧ b ∉ range upsilon)) =
      S.stack.refs.filter (fun b => decide (b≤x)) := by
    apply List.filter_congr
    intro b H
    simp [inner_ref_not_root S.legal H]
  rw [A,B,List.nil_append]

private theorem stack_refs_inj {C : Block} {r t : Stack C} (E : r.refs=t.refs) : r=t := by
  induction r generalizing t with
  | unit =>
    cases t with
    | unit => rfl
    | push p a => simp [Stack.refs] at E
  | push r a ih =>
    cases t with
    | unit => simp [Stack.refs] at E
    | push t b =>
      have H := List.append_singleton_inj.mp (show r.refs++[a]=t.refs++[b] from E)
      rw [ih H.1,H.2]

private theorem unit_of_empty_refs {C : Block} {s : Stack C} (E : s.refs=[]) : s=.unit := by
  cases s with
  | unit => rfl
  | push r a => simp [Stack.refs] at E

private theorem same_blocks_of_contained {C D : Block} (s : State C) (t : State D)
    (X : s.x=t.x) (S : C.floor≤s.x) (T : D.floor≤t.x) : C=D := by
  have A : upsilonSeg s.x=(C.limit,C.width) := upsilonSeg_unique C.valid
    ((le_max_left _ _).trans S)
    (s.inside.trans_eq ((s.stack.shared_inf s.legal).trans (upsilon_add_one _).symm))
  have B : upsilonSeg t.x=(D.limit,D.width) := upsilonSeg_unique D.valid
    ((le_max_left _ _).trans T)
    (t.inside.trans_eq ((t.stack.shared_inf t.legal).trans (upsilon_add_one _).symm))
  have E := A.symm.trans ((congrArg upsilonSeg X).trans B)
  rcases C with ⟨cl,cw,cv,cc⟩
  rcases D with ⟨dl,dw,dv,dc⟩
  simpa using E

private theorem same_local_if_refs_match {C D : Block} (s : State C) (t : State D)
    (X : s.x=t.x) (E : s.stack.refs=t.stack.refs)
    (S : ∀ b∈s.stack.refs,b≤s.x) (T : ∀ b∈t.stack.refs,b≤t.x) :
    localCountableFix s=localCountableFix t := by
  by_cases sc : C.floor≤s.x
  · by_cases tc : D.floor≤t.x
    · have J := same_blocks_of_contained s t X sc tc
      subst D
      have R := stack_refs_inj E
      have A : s=t := by
        rcases s with ⟨r,x,ok,cap,ins⟩
        rcases t with ⟨r',x',ok',cap',ins'⟩
        change r=r' at R
        change x=x' at X
        subst r'
        subst x'
        rfl
      rw [A]
    · have Z : t.stack.refs=[] := by
        cases H : t.stack.refs with
        | nil => rfl
        | cons b q =>
          have bM : b∈t.stack.refs := by simp [H]
          exact (tc ((inner_ref_data t.legal _ bM).1.le.trans (T b bM))).elim
      exact virtual_states_agree s.x s t rfl X.symm (unit_of_empty_refs (E.trans Z)) (unit_of_empty_refs Z)
  · have Z : s.stack.refs=[] := by
      cases H : s.stack.refs with
      | nil => rfl
      | cons b q =>
        have bM : b∈s.stack.refs := by simp [H]
        exact (sc ((inner_ref_data s.legal _ bM).1.le.trans (S b bM))).elim
    exact virtual_states_agree s.x s t rfl X.symm (unit_of_empty_refs Z) (unit_of_empty_refs (E.symm.trans Z))

private theorem projection_form {r : List O} {x : O} (V : ValidKappa r x) :
    (∃ ct : x < ω₁, effectiveRefs r x=[] ∧ trackingPair r x=globalFix x ct) ∨
      ∃ C : Block, ∃ s : State C, s.x=x ∧ s.stack.refs=effectiveRefs r x ∧
        (∀ b∈s.stack.refs,b≤s.x) ∧ trackingPair r x=localCountableFix s := by
  rcases V with ⟨rfl,ct⟩ | ⟨S,N,⟨cap,ins⟩ | ⟨closed,U⟩⟩
  · exact .inl ⟨ct,rfl,by rw [trackingPair,if_pos rfl,dif_pos ct]⟩
  · let t : State S.block := ⟨S.stack,x,S.legal,cap,ins⟩
    obtain ⟨s,X,R,P⟩ := prune_local_scope t
    have A : s.stack.refs=effectiveRefs r x := R.trans (effective_scope_refs S x).symm
    have D : trackingPair r x=localCountableFix t := by
      have E := tracking_pair_from_state t (S.refs.symm ▸ N)
      change trackingPair S.stack.fullRefs x=_ at E
      rwa [S.refs] at E
    refine .inr ⟨_,s,X,A,?_,D.trans P.symm⟩
    intro b H
    rw [R] at H
    exact X.symm ▸ of_decide_eq_true (List.mem_filter.1 H).2
  · have ct : x < ω₁ := closed.symm ▸ infOp_lt_omega1 (S.stack.baseE S.legal) (S.stack.countable_base S.legal)
    have root : x∈range upsilon := ⟨_,(upsilon_add_one (S.block.limit+(S.block.width:O))).trans
      ((S.stack.shared_inf S.legal).symm.trans closed.symm)⟩
    have Z : effectiveRefs r x=[] := by rw [effective_scope_refs S,U]; rfl
    refine .inl ⟨ct,Z,?_⟩
    let E : Nonempty (Scope r) := ⟨S⟩
    have Q : Classical.choice E=S := scope_unique N _ _
    rw [trackingPair,if_neg N,dif_pos E,Q,scopeFix,dif_neg (fun h => h.2.ne closed),if_pos ⟨closed,U⟩,
      globalFix_root ct root]

theorem public_pair_agrees_on_effective_refs {r t : List O} {x : O} (R : ValidKappa r x)
    (T : ValidKappa t x) (E : effectiveRefs r x=effectiveRefs t x) :
    trackingPair r x=trackingPair t x := by
  rcases projection_form R with ⟨ct,rn,rx⟩|⟨C,s,sx,sr,ss,rx⟩
  · rcases projection_form T with ⟨ct',_,tx⟩|⟨D,q,qx,qt,_,tx⟩
    · rw [rx,tx]
    · have U := unit_of_empty_refs (qt.trans (E.symm.trans rn))
      have J : globalFix q.x (qx.symm ▸ ct)=globalFix x ct := by congr
      have Q := (virtual_state_is_global q U (qx.symm ▸ ct)).trans J
      exact rx.trans (Q.symm.trans tx.symm)
  · rcases projection_form T with ⟨ct,tn,tx⟩|⟨D,q,qx,qt,qq,tx⟩
    · have U := unit_of_empty_refs (sr.trans (E.trans tn))
      have J : globalFix s.x (sx.symm ▸ ct)=globalFix x ct := by congr
      exact rx.trans ((virtual_state_is_global s U (sx.symm ▸ ct)).trans (J.trans tx.symm))
    · rw [rx,tx]
      exact same_local_if_refs_match s q (sx.trans qx.symm) (sr.trans (E.trans qt.symm)) ss qq

#print axioms prune_local_scope
#print axioms virtual_state_is_global
#print axioms public_pair_agrees_on_effective_refs
end
end LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
