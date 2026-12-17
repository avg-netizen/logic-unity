import LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
namespace LogicUnity.CrossRepo.Wilken2021W193ChiZeroSeparator
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval nuPrincipal)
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
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (nextRows nextRows_eq_ec)
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W186StrictNuLower (operator_nu_strict_base)
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (Tracking)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension (Anchored ceiling)
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization (stack_mu)
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness (scopedLength)
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification (stack_last_full)
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier (segmentMu_le_inf)
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation (valueAt_append_rows)
noncomputable section
theorem scope_kappa_eps_successor {r : List O} (S : Scope r) (N : r≠[]) {x : O}
    (E : IsEps x) (Cap : x+1 ≤ S.stack.cap) (Ins : x+1 < infOp S.stack.base) :
    fixedOps.kappa r (x+1)=(trackingPair r x).total+1 := by
  let s : State S.block := ⟨S.stack,x+1,S.legal,Cap,Ins⟩
  have x1 := one_lt_of_eps E
  have P : IsAddPrincipal x := epsP₁₉ E
  have z : s.x≠0 := (lt_add_one x).bot_lt.ne'
  have nP : ¬ IsAddPrincipal s.x := by
    intro Q
    exact (lt_irrefl _) (Q.1 (lt_add_one x) (x1.trans (lt_add_one x)))
  let K := chosenCut s z nP
  have Kd : K.d < x+1 := by
    apply K.dle.lt_of_ne
    intro eq
    have H := K.d_smaller
    change scopedLength _ _ K.d < scopedLength _ _ (x+1) at H
    rw [eq] at H
    exact (lt_irrefl _) H
  have Kg : K.g ≤ x := by
    apply Order.lt_add_one_iff.1
    apply K.gle.lt_of_ne
    intro eq
    exact nP (eq ▸ K.principal)
  have gg : K.g=x := by
    refine Kg.antisymm (le_of_not_gt ?_)
    intro lt
    by_cases H : K.d<x
    · exact (P.1 lt H).not_ge ((lt_add_one x).le.trans_eq K.sum_eq.symm)
    · have lo : x ≤ K.d := le_of_not_gt H
      have A : K.g+K.d=K.d := by
        conv_lhs => arg 2; rw [← Ordinal.add_sub_cancel_of_le lo]
        rw [← add_assoc,P.1.add_eq_right lt,Ordinal.add_sub_cancel_of_le lo]
      exact Kd.ne (A.symm.trans K.sum_eq)
  have d1 : K.d=1 := by
    have A : K.g+K.d=x+1 := K.sum_eq
    rw [gg] at A
    simpa only [Ordinal.add_sub_cancel] using congrArg (fun a : O => a-x) A
  let g := s.cut K.g K.gle
  let d := s.cut K.d K.dle
  have es : trackingPair r (x+1)=localCountableFix s := by
    have A := tracking_pair_from_state s (S.refs.symm ▸ N)
    change trackingPair S.stack.fullRefs (x+1)=_ at A
    rwa [S.refs] at A
  have eg : trackingPair r x=localCountableFix g := by
    have A := tracking_pair_from_state g (S.refs.symm ▸ N)
    change trackingPair S.stack.fullRefs K.g=_ at A
    rwa [S.refs,gg] at A
  have ed : trackingPair r 1=localCountableFix d := by
    have A := tracking_pair_from_state d (S.refs.symm ▸ N)
    change trackingPair S.stack.fullRefs K.d=_ at A
    rwa [S.refs,d1] at A
  have k1 : (trackingPair r 1).1=1 := by
    simpa only [Nat.cast_one,fixedOps] using tracking_finite_kappa S 1 ((natCast_lt_omega0 1).trans omega0_lt_omega_one)
  have U := fixed_sum (fun y h => (globalFix y (h.trans S.block.small)).2) s z nP
  change localCountableFix s=((localCountableFix g).total+(localCountableFix d).1,(localCountableFix d).2) at U
  change (trackingPair r (x+1)).1=_
  rw [es,U,← eg,← ed,k1]

private theorem scope_eval_gt_one {r : List O} (S : Scope r) (N : r≠[])
    (E : IsEps S.stack.base) : 1 < eval r := by
  have A := Wilken2021W25Evaluator.evalO_isAddPrincipal r
  refine (one_le_iff_pos.2 A.2.bot_lt).lt_of_ne ?_
  intro eq
  have oneSeg : upsilonSeg (1:O)=(0,0) :=
    upsilonSeg_eq_zero_iff.2 (by rw [upsilon_one]; exact lt_infOp (.inl rfl))
  have oneT : tsExt (1:O)=[1] := by
    unfold tsExt
    rw [oneSeg]
    simp [upsilon_zero,tsBase,tsAt]
  have R := (Wilken2021W25Evaluator.repaired_thm336).2.1 _ (scope_reference_ts S N)
  have R' : r=[1] := R.symm.trans ((congrArg tsExt eq.symm).trans oneT)
  have last := (congrArg List.getLast? S.refs).symm.trans (stack_last_full S.stack (S.refs.symm ▸ N))
  have L := (congrArg List.getLast? R').symm.trans last
  have E1 : (1:O)=S.stack.base := Option.some.inj L
  exact (one_lt_of_eps E).ne E1

theorem chi_zero_nu_middle_separator (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (N : indexOf c=some (.nu y)) (D : ec c=some d.rows)
    (chi : chiExt (baseΩ (tEnd u)) (tEnd v)=0) :
    let middle := c.rows++[[rhoExt (baseΩ (tEnd u)) (tEnd v)+1]]
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd < value fixedOps middle ∧ value fixedOps middle < value fixedOps c.rows+dc := by
  let i := p.length+1
  let j := pre.length+1
  let a := tEnd u
  let x := tEnd v
  let refs := rs c.rows i j
  let old := value fixedOps c.rows
  have len : c.rows.length=i := by simp [shape,i]
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := len.ge
  have jl : 1 ≤ j := by simp [j]
  have ww : (rowAt c.rows i).length=j+1 := by simp [shape,i,j,rowAt,Nat.add_assoc]
  have jh : j < (rowAt c.rows i).length := by rw [ww]; omega
  have ep : endpoint c.rows i j=a := by simp [shape,i,j,a,endpoint,nth,entryAt]
  have mb : (maxBase c.rows i).value=a := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (ww.symm ▸ (by omega : 1 < j+1)),ww,Nat.add_sub_cancel,ep]
  have lx : lastEnd c.rows i=x := by simp [shape,i,x,lastEnd,rowAt]
  have Pick : choose (j+1) a x=some (.nu y) := by
    have N' : indexOf c=choose (j+1) a x := by
      change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=_
      rw [len,ww,mb,lx]
    exact N'.symm.trans N
  obtain ⟨up,eps,nr,yEq⟩ := choose_nu_data Pick
  have ae := (edge_current G.1.1 il ih jl jh).1
  have md := G.2.1 i j il ih jl jh
  rw [ep] at ae md
  have rho : rhoExt (baseΩ a) x=x := rho_epsilon_exact ae eps up
    (Sub.trans_le (segmentMu_le_inf ae md))
  have bound := tailCritical_global (z:=x) ae md
  have Sub' : x < segmentMu a := Sub
  have χ : chiExt (baseΩ a) x=0 := chi
  rw [tailCritical,if_pos Sub',if_pos χ,rho] at bound
  have c1 : x+1 ≤ globalLambda a :=
    Order.lt_add_one_iff.1 (((add_lt_add_iff_left x).2 (one_lt_of_eps ae)).trans_le bound)
  have U := (refs_admissibility c G.1 G.2.1 i il ih).2 j jl jh
  obtain ⟨l,L,A⟩ := U
  change Anchored l refs (endpoint c.rows i j) at A
  rw [ep] at A
  have rp := List.mem_of_getElem? (row_lookup il ih)
  have uIn : nth c.rows i j=u := by simp [shape,i,j,nth,entryAt]
  have mU := actual_operand_mem c il ih jl jh.le
  rw [uIn] at mU
  have un := (good_regular c G.1 nz).pos _ rp _ mU
  have ac : a < ω₁ := (tEnd_le un).trans_lt (G.2.2 _ rp _ mU)
  obtain ⟨S,base,C⟩ := Scope.ofAnchor L A ac
  change S.stack.base=a at base
  have R : refs≠[] := by change rs c.rows i j≠[]; rw [rs_append il jl jh.le]; simp
  have Cap : x+1 ≤ S.stack.cap := by rw [C,ceiling,if_neg (one_lt_of_eps ae).ne']; exact c1
  have Ins : x+1 < infOp S.stack.base := by
    refine (Cap.trans (stack_cap_le_inf S.legal)).lt_of_ne ?_
    intro E
    have p := opow_infOp (S.stack.baseE S.legal)
    have T : IsSuccLimit (infOp S.stack.base) :=
      isSuccLimit_of_isPrincipal_add (one_lt_of_eps p) (principal_of_eps p)
    rw [← E] at T
    exact not_isSuccLimit_add_one x T
  have κ1 := scope_kappa_eps_successor S R eps Cap Ins
  have eval1 : 1 < tailValue fixedOps c.rows i j :=
    (nonfinal_tail_is_eval c G T nz il ih jl jh).symm ▸ scope_eval_gt_one S R (base.symm ▸ ae)
  let middle := c.rows++[[x+1]]
  have mv : value fixedOps middle=old+((trackingPair refs x).total+1) := by
    have le : middle.length=i+1 := by simp [middle,len]
    have w1 : (rowAt middle (i+1)).length=1 := by simp [middle,len,rowAt]
    have rw0 : rowAt middle i=rowAt c.rows i := rowAt_append [[x+1]] il ih
    have e := appended_head_after_wide c.nonempty [x+1]
      (show 1 < (rowAt c.rows c.rows.length).length from len.symm ▸ (ww.symm ▸ (by omega : 1 < j+1)))
    rw [len,ww,Nat.add_sub_cancel] at e
    unfold value
    rw [le,w1]
    obtain ⟨k,kk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    have oldAt : valueAt fixedOps middle k.succ (rowAt middle k.succ).length=old := by
      rw [← kk,rw0]
      exact (valueAt_append_rows fixedOps c.nonempty [[x+1]] ih _).trans
        (by change valueAt fixedOps c.rows i (rowAt c.rows i).length=valueAt fixedOps c.rows c.rows.length (rowAt c.rows c.rows.length).length; rw [len])
    rw [kk,valueAt,oldAt]
    change old+fixedOps.kappa (ers middle (k.succ+1) 1) (nth middle (k.succ+1) 1)=_
    rw [← kk]
    have W : nth middle (i+1) 1=x+1 := by simp [middle,len,nth,entryAt]
    rw [e,W,κ1]
  obtain ⟨dc,dd,Dc,Dd,Cd,De,_⟩ := submaximal_nu_exact_loss c d G T nz p pre u v y shape Sub N D
  have C0 : dc=(trackingPair refs x).total+tailValue fixedOps c.rows i j := by
    simpa [refs,x,a,χ,i,j] using Cd
  change ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
    value fixedOps d.rows+dd < value fixedOps (c.rows++[[rhoExt (baseΩ a) x+1]]) ∧
      value fixedOps (c.rows++[[rhoExt (baseΩ a) x+1]]) < value fixedOps c.rows+dc
  rw [rho]
  refine ⟨dc,dd,Dc,Dd,?_,?_⟩
  · change value fixedOps d.rows+dd < value fixedOps middle
    rw [De,mv]
    apply (add_lt_add_iff_left old).2
    exact (show (trackingPair refs x).2 ≤ (trackingPair refs x).total from le_add_self).trans_lt (lt_add_one _)
  · change value fixedOps middle < old+dc
    rw [mv,C0]
    exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 eval1)

#print axioms scope_kappa_eps_successor
#print axioms chi_zero_nu_middle_separator
end
end LogicUnity.CrossRepo.Wilken2021W193ChiZeroSeparator
