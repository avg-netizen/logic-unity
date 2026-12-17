import LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
namespace LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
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
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W163KappaUnitFallback
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
  (eval kappaPrincipal kappa_fixes_upsilon kappa_closed_upper kappa_equals_segment_eval
    principal_segment_ts nuPrincipal nu_domain nu_assignment)
noncomputable section

private theorem singleton_global_eval {l x : O} (L : l=0 ∨ IsSuccLimit l)
    (P : IsAddPrincipal x) (lo : upsilon l≤x) (hi : x≤upsilon (l+1)) :
    paperGlobalPrincipal x=eval [x] := by
  rcases lo.eq_or_lt with e | lt
  · subst x
    have ne : l≠0 := fun eq => P.2 (by simp [eq,upsilon_zero])
    have S : upsilonSeg (upsilon l)=(l,0) := upsilonSeg_unique L (by simp)
      (by simpa using upsilon_strictMono (lt_add_one l))
    have ts : tsExt (upsilon l)=[upsilon l] := by
      unfold tsExt
      rw [S]
      simp [tsBase_self (.inr (upsilon_eps l ne))]
    rw [paperGlobalPrincipal,if_pos (show upsilon l∈range upsilon from ⟨l,rfl⟩),← ts]
    exact (LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.2.1 _ P |>.symm
  · have A := kappa_equals_segment_eval (m := 0) L P (by simpa using lt) (by simpa using hi)
    have G : paperGlobalPrincipal x=kappaPrincipal x := by
      by_cases R : x∈range upsilon
      · obtain ⟨j,rfl⟩ := R
        rw [paperGlobalPrincipal,if_pos (show upsilon j∈range upsilon from ⟨j,rfl⟩),kappa_fixes_upsilon]
      · have hh : x < upsilon (l+1) := hi.lt_of_ne (fun e => R ⟨l+1,e.symm⟩)
        have S := upsilonSeg_unique (m := 0) L (by simpa using lt.le) (by simpa using hh)
        simp [paperGlobalPrincipal,R,S]
    simpa [segPrefix] using G.trans A

private theorem eps_mnf {x : O} (e : IsEps x) : mnfFactors x=[x] := by
  apply mnf_unique (mnf_normal x)
  · exact ⟨by simp,by simp [epsMult₁₉ e,epsP₁₉ e]⟩
  · simp [mnf_prod (epsP₁₉ e)]

theorem head_scope_code {r : List O} (S : Scope r) {x : O} (P : IsAddPrincipal x)
    (base : S.stack.base ≤ x) (cap : x ≤ S.stack.cap)
    (ad : S.stack.base=1 ∨ (S.stack.base < x ∧ IsEps x)) :
    IsExtTS (r++[x]) ∧ fixedOps.kappa r x=eval (r++[x]) := by
  have roof := cap.trans (stack_cap_le_inf S.legal)
  by_cases er : r=[]
  · have R : S.stack.fullRefs=[] := S.refs.trans er
    have c0 : segPrefix S.block.limit S.block.width=[] := (List.append_eq_nil_iff.1 R).1
    have m : S.block.width=0 := by
      have H := congrArg List.length c0
      rwa [Wilken2021.segPrefix_length] at H
    have lo : upsilon S.block.limit ≤ x := by
      have bl := ((le_max_left _ _ : upsilon (S.block.limit+(S.block.width:O)) ≤ S.block.floor).trans
        (S.stack.floor_le S.legal)).trans base
      simpa [m] using bl
    have hi : x ≤ upsilon (S.block.limit+1) := by
      have R := roof.trans_eq (S.stack.shared_inf S.legal)
      unfold Block.floor at R
      rw [← upsilon_add_one,m] at R
      simpa using R
    have ct : x < ω₁ := roof.trans_lt (infOp_lt_omega1 (S.stack.baseE S.legal) (S.stack.countable_base S.legal))
    refine ⟨⟨S.block.limit, S.block.valid,x,P,.inl ⟨by simp [er],lo,hi⟩⟩,?_⟩
    rw [er,List.nil_append,fixed_kappa_global _ ct P]
    exact singleton_global_eval S.block.valid P lo hi
  · have up : S.stack.base < x ∧ IsEps x := ad.resolve_left (fun e => by
      have E := stack_last_full S.stack (S.refs.symm ▸ er)
      rw [e] at E
      have m : (1:O)∈S.stack.fullRefs := List.mem_of_getLast? E
      rcases List.mem_append.1 m with H | H
      · obtain ⟨j,J⟩ := (segprefix_root _ _ _ H).1
        by_cases z : j=0
        · simp [z,upsilon_zero] at J
        · exact (one_lt_of_eps (upsilon_eps j z)).ne' J
      · exact (inner_ref_data S.legal _ H).1.not_ge (le_max_right _ _))
    rcases roof.lt_or_eq with h | eq
    · let s : State S.block := ⟨S.stack,x,S.legal,cap,h⟩
      have mu : x ≤ segmentMu S.stack.base := by
        rw [← stack_mu S.legal (S.refs.symm ▸ er)]
        exact S.stack.next_mu S.legal up.2 up.1 h cap
      have T : IsLamTS S.block.limit (r++[x]) := by
        have a : r.getLast?=some S.stack.base :=
          (congrArg List.getLast? S.refs).symm.trans (stack_last_full S.stack (S.refs.symm ▸ er))
        have last : r.getLast er=S.stack.base := Option.some.inj ((List.getLast?_eq_some_getLast er).symm.trans a)
        have e : r=r.dropLast++[S.stack.base] :=
          (List.dropLast_append_getLast er).symm.trans (congrArg (fun z => r.dropLast++[z]) last)
        have A : IsLamRS S.block.limit r := Eq.mp (congrArg (IsLamRS S.block.limit) S.refs)
          (S.stack.refs_lam S.legal)
        have B := Eq.mp (congrArg (IsLamRS S.block.limit) e) A
        exact Eq.mpr (congrArg (fun q => IsLamTS S.block.limit (q++[x])) e)
          ((nu_domain B _).2 ⟨P,(one_lt_of_eps up.2),mu⟩)
      refine ⟨⟨_,T⟩,?_⟩
      rw [operator_principal_state S s rfl P,repaired_principal_cut s P,activeCut,
        if_pos ((S.stack.floor_le S.legal).trans_lt up.1)]
      have F : S.stack.fullRefs.filter (fun b => decide (b<x))=r := by
        refine Eq.trans ?_ S.refs
        apply List.filter_eq_self.2
        intro y ym
        rcases List.mem_append.1 ym with m | m
        · exact decide_eq_true (((segprefix_root _ _ _ m).2.trans (le_max_left _ _)).trans_lt
            ((S.stack.floor_le S.legal).trans_lt up.1))
        · exact decide_eq_true ((S.stack.bases_le S.legal _ (Wilken2021W151StackCriticalWindows.ref_is_base m)).trans_lt up.1)
      change evalCut (S.stack.fullRefs.filter (fun b => decide (b < x))) x=eval (r++[x])
      rw [F,evalCut,eps_mnf up.2]
      simp
    · have U : S.stack=.unit := by
        by_contra u
        exact (cap.trans_lt (S.stack.cap_lt S.legal u)).ne eq
      have R : r=segPrefix S.block.limit S.block.width := S.refs.symm.trans (by rw [U]; simp [Stack.fullRefs,Stack.refs])
      have X : x=upsilon (S.block.limit+(S.block.width:O)+1) :=
        eq.trans ((S.stack.shared_inf S.legal).trans (upsilon_add_one _).symm)
      have o : upsilon (S.block.limit+(S.block.width:O)) < x := by rw [X]; exact upsilon_strictMono (lt_add_one _)
      refine ⟨⟨S.block.limit,Eq.mpr (congrArg (fun q => IsLamTS S.block.limit (q++[x])) R) (principal_segment_ts S.block.valid P o X.le)⟩,?_⟩
      have H := operator_closed_roof S U
      rw [← eq] at H
      calc
        fixedOps.kappa r x = paperGlobalPrincipal x := H
        _ = x := if_pos ⟨_,X.symm⟩
        _ = eval (segPrefix S.block.limit S.block.width++[x]) := by
          rw [X,kappa_closed_upper S.block.valid,kappa_fixes_upsilon]
        _ = eval (r++[x]) := congrArg (fun q => eval (q++[x])) R.symm

private theorem operands_countable {c : IndexChain} (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length) (jl : 1 ≤ j) (jh : j ≤ (rowAt c.rows i).length) :
    IsAddPrincipal (endpoint c.rows i j) ∧ endpoint c.rows i j < ω₁ := by
  have R : rowAt c.rows i∈c.rows := List.mem_of_getElem? (row_lookup il ih)
  have M : nth c.rows i j∈rowAt c.rows i := by rw [nth_current il ih jl jh]; exact List.getElem_mem _
  have z := (good_regular c G.1 nz).pos _ R _ M
  exact ⟨tEnd_spec z,(tEnd_le z).trans_lt (G.2.2 _ R _ M)⟩

theorem recover_head_sequence (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i : ℕ} (I : i<c.rows.length)
    (ad : (unit c.rows (i+1)).value=1 ∨
      ((unit c.rows (i+1)).value < endpoint c.rows (i+1) 1 ∧ IsEps (endpoint c.rows (i+1) 1))) :
    tsExt (tailValue fixedOps c.rows (i+1) 1)=rs c.rows (i+1) 1 := by
  let x := endpoint c.rows (i+1) 1
  let r := rs c.rows (i+1) 0
  have rn : rowAt c.rows (i+1)≠[] :=
    c.nonemptyRow _ (List.mem_of_getElem? (row_lookup (by omega) (by omega)))
  have p1 : 1≤(rowAt c.rows (i+1)).length := List.length_pos_iff.2 rn
  obtain ⟨P,ct⟩ := operands_countable G nz (i := i+1) (j := 1) (by omega) (by omega) le_rfl p1
  have lo := unit_le_head G T nz I
  obtain ⟨⟨l,L,A⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 (i+1) (by omega) (by omega)).1
  obtain ⟨S,b,f⟩ := Scope.ofAnchor L A (lo.trans_lt ct)
  have B := head_scope_code S P (b ▸ lo) (cap.trans_eq f.symm)
    (show S.stack.base=1 ∨ (S.stack.base<x ∧ IsEps x) from b ▸ ad)
  rw [actual_head_kappa c G T nz I]
  change tsExt (fixedOps.kappa r x)=rs c.rows (i+1) 1
  rw [B.2,(LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336).2.1 _ B.1]
  simpa [r,x] using (rs_append (r := c.rows) (i := i+1) (j := 1) (by omega) le_rfl p1).symm

theorem recover_nu_sequence (c : IndexChain) (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length)
    (x1 : 1 < endpoint c.rows i (j+1)) :
    tsExt (tailValue fixedOps c.rows i (j+1))=rs c.rows i (j+1) := by
  let x := endpoint c.rows i (j+1)
  let r := rs c.rows i j
  obtain ⟨P,_⟩ := operands_countable G nz il ih (j := j+1) (by omega) (by omega)
  obtain ⟨_,ac⟩ := operands_countable G nz il ih jl jh.le
  obtain ⟨l,L,A⟩ := (refs_admissibility c G.1 G.2.1 i il ih).2 j jl jh
  obtain ⟨S,b,_⟩ := Scope.ofAnchor L A ac
  have re := rs_append (r := c.rows) (i := i) (j := j) il jl jh.le
  have nr : r≠[] := by change rs c.rows i j≠[]; rw [re]; simp
  have M := (edge_current G.1.1 il ih jl jh).2
  have R : rowAt c.rows i∈c.rows := List.mem_of_getElem? (row_lookup il ih)
  have J : nth c.rows i (j+1)∈rowAt c.rows i := by rw [nth_current il ih (by omega) (by omega)]; exact List.getElem_mem _
  have q := (good_regular c G.1 nz).pos _ R _ J
  have mx : x ≤ S.stack.μ := by
    rw [stack_mu S.legal (S.refs.symm ▸ nr),b]
    exact (tEnd_le q).trans M
  have pair : IsLamRS S.block.limit r :=
    Eq.mp (congrArg (IsLamRS S.block.limit) S.refs) (S.stack.refs_lam S.legal)
  have U : IsLamTS S.block.limit (r++[x]) := by
    have a : r.getLast?=some S.stack.base :=
      (congrArg List.getLast? S.refs).symm.trans (stack_last_full S.stack (S.refs.symm ▸ nr))
    have last : r.getLast nr=S.stack.base := Option.some.inj ((List.getLast?_eq_some_getLast nr).symm.trans a)
    have e : r=r.dropLast++[S.stack.base] :=
      (List.dropLast_append_getLast nr).symm.trans (congrArg (fun z => r.dropLast++[z]) last)
    have B := Eq.mp (congrArg (IsLamRS S.block.limit) e) pair
    have xmu := mx.trans_eq (stack_mu S.legal (S.refs.symm ▸ nr))
    exact Eq.mpr (congrArg (fun q => IsLamTS S.block.limit (q++[x])) e) ((nu_domain B _).2 ⟨P,x1,xmu⟩)
  unfold tailValue evalArgument
  rw [if_neg (by omega : j+1≠1),ers_row_entry _ il jl]
  change tsExt (fixedOps.nu r x)=_
  rw [fixed_nu_principal nr S mx P x1,nu_assignment U]
  simpa [r,x] using (rs_append (r := c.rows) (i := i) (j := j+1) il (by omega) (by omega)).symm

#print axioms head_scope_code
#print axioms recover_head_sequence
#print axioms recover_nu_sequence
end
end LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
