import LogicUnity.CrossRepo.Wilken2021W164HeadHistoryProjection

namespace LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W163KappaUnitFallback
open LogicUnity.CrossRepo.Wilken2021W164HeadHistoryProjection
noncomputable section

private theorem unit_roots {r : List O} (S : Scope r) (U : S.stack=.unit) :
    ∀ b∈r,b∈range upsilon := by
  rw [← S.refs,U]
  simpa [Stack.fullRefs,Stack.refs] using fun b m => (segprefix_root S.block.limit S.block.width b m).1

theorem operator_no_eligible_names {r : List O} {x : O} (P : IsAddPrincipal x) (V : ValidKappa r x)
    (R : ∀ b∈r,b≤x → b∈range upsilon) : fixedOps.kappa r x=paperGlobalPrincipal x := by
  rcases V with ⟨rfl,h⟩ | ⟨S,ne,⟨ca,ins⟩ | ⟨rfl,U⟩⟩
  · exact fixed_kappa_global _ h P
  · let s : State S.block := ⟨S.stack,x,S.legal,ca,ins⟩
    rw [operator_principal_state S s rfl P]
    apply principal_no_interior s P
    intro b m
    apply le_of_not_gt
    intro h
    exact inner_ref_not_root S.legal m (R b (S.refs ▸ List.mem_append_right _ m) h.le)
  · exact operator_closed_roof S U

theorem operator_principal_projection {r t : List O} {x : O} (P : IsAddPrincipal x)
    (Vr : ValidKappa r x) (Vt : ValidKappa t x) (L : ∀ S : Scope t,t≠[] → S.block.floor≤x)
    (F : t=r.filter (fun b => decide (b≤x)) ∨
      ((∀ b∈t,b∈range upsilon) ∧ ∀ b∈r,b≤x → b∈range upsilon)) :
    fixedOps.kappa r x=fixedOps.kappa t x := by
  have no (H : ∀ b∈t,b∈range upsilon) (E : t=r.filter (fun b => decide (b≤x))) :
      fixedOps.kappa r x=fixedOps.kappa t x :=
    (operator_no_eligible_names P Vr (fun b bm bx => H b (E.symm ▸ List.mem_filter.2 ⟨bm,decide_eq_true bx⟩))).trans
      (operator_no_eligible_names P Vt (fun b bm _ => H b bm)).symm
  rcases F with E | ⟨A,B⟩
  · rcases Vt with ⟨tn,h⟩ | ⟨T,tn,⟨tc,ti⟩ | ⟨tx,tu⟩⟩
    · exact no (by simp [tn]) E
    · rcases Vr with ⟨rn,h⟩ | ⟨S,_,⟨sc,si⟩ | ⟨sx,su⟩⟩
      · exact no (by simp [E,rn]) E
      · let s : State S.block := ⟨S.stack,x,S.legal,sc,si⟩
        let t : State T.block := ⟨T.stack,x,T.legal,tc,ti⟩
        rw [operator_principal_state S s rfl P,operator_principal_state T t rfl P]
        exact principal_exact_filter s t rfl P (L T tn) (T.refs.trans (E.trans (congrArg _ S.refs.symm)))
      · exact no (fun b bm => unit_roots S su b
          ((List.mem_filter.1 (E ▸ bm)).1)) E
    · exact no (unit_roots T tu) E
  · exact (operator_no_eligible_names P Vr B).trans
      (operator_no_eligible_names P Vt (fun b bm _ => A b bm)).symm

theorem unit_le_head {c : IndexChain} (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i : ℕ} (I : i<c.rows.length) :
    (unit c.rows (i+1)).value ≤ endpoint c.rows (i+1) 1 := by
  let p := c.rows.take i
  let r := rowAt c.rows (i+1)
  have R : c.rows[i]?=some r := by simpa [r] using row_lookup (g := c.rows) (i := i+1) (by omega) (by omega)
  obtain ⟨il,er⟩ := List.getElem?_eq_some_iff.1 R
  have eq : c.rows=(p++[r])++c.rows.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop (i+1) c.rows,List.take_succ_eq_append_getElem il,er]
  have nr : r≠[] := c.nonemptyRow r (List.mem_of_getElem? R)
  obtain ⟨u,q,rq⟩ := List.exists_cons_of_ne_nil nr
  have X : endpoint c.rows (i+1) 1=tEnd u := by simp [endpoint,nth,entryAt,R,rq]
  have nz' : u≠0 := (good_regular c G.1 nz).pos r (List.mem_of_getElem? R) u (by simp [rq])
  have cut : indexPrefix c.rows i 0=p++[[u]] := by simp [indexPrefix,p,R,rq]
  let d : IndexChain := ⟨p++[[u]],by simp,by
    intro a m
    rcases List.mem_append.1 m with m | m
    · exact c.nonemptyRow a ((List.take_sublist _ _).subset m)
    · rw [List.mem_singleton] at m; simp [m]⟩
  have dt : Tracking d := by
    by_cases same : d.rows=c.rows
    · have ext {a b : IndexChain} (e : a.rows=b.rows) : a=b := by cases a; cases b; cases e; rfl
      exact ext same ▸ T
    · have D : (i,0)∈dom c.rows := dom_iff_row.2 ⟨r,R,List.length_pos_iff.2 nr⟩
      exact tracking_prefix T ⟨(i,0),D,cut.symm,same⟩
  have nonzero : d.rows≠[[0]] := by
    intro e
    have H := congrArg List.getLast? e
    simp [d] at H
    exact nz' H
  have gd := good_regular d ((tracking_iff d).1 dt).1 nonzero
  have P : p.length=i := by simp [p,min_eq_left I.le]
  have U := unit_le_initial_singleton p u gd
  have A := same_head_unit p nr (by simp : [u]≠[]) (by simp [rq,headVal] : headVal r=headVal [u])
  have E := unit_append (by simp : p++[r]≠[]) (c.rows.drop (i+1))
    (i := i+1) (by omega) (by simp [P])
  rw [← eq] at E
  rw [P] at A U
  exact (congrArg UnitRef.value (E.trans A)).trans_le (U.trans_eq X.symm)

theorem selected_head_valid (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i : ℕ} (I : i<c.rows.length) :
    let x := endpoint c.rows (i+1) 1
    let refs := rs c.rows (i+1) 0
    ValidKappa refs x ∧ ∀ S : Scope refs,refs≠[] → S.block.floor≤x := by
  let x := endpoint c.rows (i+1) 1
  let refs := rs c.rows (i+1) 0
  have rc : rowAt c.rows (i+1)∈c.rows := List.mem_of_getElem? (row_lookup (by omega) (by omega))
  have r1 : 1≤(rowAt c.rows (i+1)).length := List.length_pos_iff.2 (c.nonemptyRow _ rc)
  have b : (unit c.rows (i+1)).value ≤ x := unit_le_head G T nz I
  have um : nth c.rows (i+1) 1 ∈ rowAt c.rows (i+1) := by
    rw [nth_current (by omega) (by omega) le_rfl r1]
    exact List.getElem_mem _
  have u0 : nth c.rows (i+1) 1≠0 := (good_regular c G.1 nz).pos _ rc _ um
  have ct : x < ω₁ := (tEnd_le u0).trans_lt (G.2.2 _ rc _ um)
  obtain ⟨⟨l,L,A⟩,ca⟩ := (refs_admissibility c G.1 G.2.1 (i+1) (by omega) (by omega)).1
  by_cases e : refs=[]
  · refine ⟨.inl ⟨e,ct⟩,?_⟩
    exact fun _ n => (n e).elim
  · obtain ⟨S,base,cap⟩ := Scope.ofAnchor L A (b.trans_lt ct)
    have xcap := ca.trans_eq cap.symm
    have inf : x ≤ infOp S.stack.base := xcap.trans (stack_cap_le_inf S.legal)
    refine ⟨.inr ⟨S,e,?_⟩,fun Z _ => scope_unique e S Z ▸ ((S.stack.floor_le S.legal).trans (base ▸ b))⟩
    rcases inf.lt_or_eq with lt | eq
    · exact .inl ⟨xcap,lt⟩
    · refine .inr ⟨eq,?_⟩
      by_contra nu
      exact (xcap.trans_lt (S.stack.cap_lt S.legal nu)).ne eq

theorem actual_head_kappa (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i : ℕ} (I : i<c.rows.length) :
    tailValue fixedOps c.rows (i+1) 1=
      fixedOps.kappa (rs c.rows (i+1) 0) (endpoint c.rows (i+1) 1) := by
  let x := endpoint c.rows (i+1) 1
  let e := ers c.rows (i+1) 1
  let s := rs c.rows (i+1) 0
  have ct : CountableGrid c.rows := by
    intro k j kl kh jl jh
    have rc : rowAt c.rows k ∈ c.rows := List.mem_of_getElem? (row_lookup kl kh)
    have m : nth c.rows k j∈rowAt c.rows k := by
      rw [nth_current kl kh jl jh]
      exact List.getElem_mem _
    exact G.2.2 _ rc _ m
  have rc : rowAt c.rows (i+1)∈c.rows := List.mem_of_getElem? (row_lookup (by omega) (by omega))
  have r1 : 1≤(rowAt c.rows (i+1)).length := List.length_pos_iff.2 (c.nonemptyRow _ rc)
  have u0 : nth c.rows (i+1) 1≠0 := by
    apply (good_regular c G.1 nz).pos _ rc
    rw [nth_current (by omega) (by omega) le_rfl r1]
    exact List.getElem_mem _
  have ep : IsAddPrincipal x := tEnd_spec u0
  have Vr : ValidKappa e x := by
    have H := all_operands G.1 G.2.1 ct (i := i+1) (j := 1) (by omega) (by omega) le_rfl r1
    exact (if_pos (rfl : (1:ℕ)=1) ▸ H).2
  have ordered : e.Pairwise (· < ·) := by
    rcases Vr with ⟨z,_⟩ | ⟨R,_,_⟩
    · simp [z]
    · rw [← R.refs]
      exact fullrefs_order R.legal
  have Hw : headArg c.rows i=x := by
    have R := row_lookup (g := c.rows) (i := i+1) (by omega) (by omega)
    have RR : c.rows[i]?=some (rowAt c.rows (i+1)) := by simpa using R
    change tEnd (headVal (rowAt c.rows (i+1)))=_
    simp [x,endpoint,nth,entryAt,RR,headVal,List.head?_eq_getElem?]
  have V := head_selected_view c G.1.1 I ordered
  change (s=e.filter (fun a => decide (a≤headArg c.rows i))) ∨ _ at V
  simp only [Hw] at V
  have D := selected_head_valid c G T nz I
  change fixedOps.kappa e x=fixedOps.kappa s x
  exact operator_principal_projection ep Vr D.1 D.2 V

theorem actual_head_kappa_all (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {i : ℕ} (I : i<c.rows.length) :
    tailValue fixedOps c.rows (i+1) 1=
      fixedOps.kappa (rs c.rows (i+1) 0) (endpoint c.rows (i+1) 1) := by
  by_cases z : c.rows=[[0]]
  · have j : i=0 := by rw [z] at I; simp at I; omega
    subst i
    have Z : tEnd (0:O)=0 := by
      have no : ¬∃ a b, IsLastSplit a b (0:O) := by
        rintro ⟨a,b,H⟩
        have h : b≤a+b := le_add_self
        rw [← H.1] at h
        exact H.2.2.1 (le_antisymm h zero_le)
      simp [tEnd,lastSplit,no]
    have s0 : upsilonSeg (0:O)=(0,0) := upsilonSeg_eq_zero_iff.2
      (zero_lt_one.trans (by rw [upsilon_one]; exact lt_infOp (.inl rfl)))
    have k : picked ([[0]] : Grid) 0=none := by simp [picked,beforeHistory,query,historyAt,compress]
    have U := picked_virtual (r := ([[0]] : Grid)) (i := 0) (by simp) k
    have R : rs ([[0]] : Grid) 1 0=[] := by
      rw [rs_virtual _ le_rfl 0 (U.symm ▸ fallback_zero_column _ _)]
      simp [rowRefs,U,fallback,virtualRefs,signature,initialSegment,firstVal,firstRow,assoc,headVal,
        scan,Z,s0,upsilon_zero]
    simp [z,R,tailValue,evalArgument,ers,ref]
  · exact actual_head_kappa c G T z I

#print axioms operator_principal_projection
#print axioms selected_head_valid
#print axioms actual_head_kappa
#print axioms actual_head_kappa_all
end
end LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
