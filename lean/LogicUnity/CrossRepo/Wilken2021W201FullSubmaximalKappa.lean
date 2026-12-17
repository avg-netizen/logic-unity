import LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
namespace LogicUnity.CrossRepo.Wilken2021W201FullSubmaximalKappa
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
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W193ChiZeroSeparator
open LogicUnity.CrossRepo.Wilken2021W194ChiOneCriticalExtension
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
open LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (CriticalAt)
noncomputable section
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

theorem submaximal_kappa_exact (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (Td : Tracking d) (p : Grid) (pre : List O) (u v y : O)
    (shape : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (N : indexOf c=some (.kappa y)) (D : ec c=some d.rows) :
    let i := p.length+1
    let j := pre.length+1
    let g := ((1-chiExt (baseΩ (tEnd u)) (tEnd v) : ℕ):O)*tailValue fixedOps c.rows i j
    let middle := c.rows++[[rhoExt (baseΩ (tEnd u)) (tEnd v)+1]]
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd+g=value fixedOps c.rows+dc ∧
      (chiExt (baseΩ (tEnd u)) (tEnd v)=0 →
        value fixedOps d.rows+dd < value fixedOps middle ∧ value fixedOps middle < value fixedOps c.rows+dc) := by
  let i := p.length+1
  let j := pre.length+1
  let a := tEnd u
  let x := tEnd v
  let refs := rs c.rows i j
  let old := value fixedOps c.rows
  let gap := ((1-chiExt (baseΩ a) x : ℕ):O)*tailValue fixedOps c.rows i j
  have len : c.rows.length=i := by simp [i,shape]
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := len.ge
  have jl : 1 ≤ j := by simp [j]
  have W : (rowAt c.rows i).length=j+1 := by simp [shape,i,j,rowAt,Nat.add_assoc]
  have big : 1 < (rowAt c.rows c.rows.length).length := by rw [len,W]; omega
  have jh : j < (rowAt c.rows i).length := by rw [W]; omega
  have X : endpoint c.rows i j=a := by simp [shape,i,j,a,endpoint,nth,entryAt]
  have mb : (maxBase c.rows i).value=a := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (W.symm ▸ (by omega : 1 < j+1)),W,Nat.add_sub_cancel,X]
  have last : lastEnd c.rows i=x := by simp [shape,i,x,lastEnd,rowAt]
  have Pick : choose (j+1) a x=some (.kappa y) := by
    change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=_ at N
    rwa [len,W,mb,last] at N
  have Sub' : x < segmentMu a := Sub
  have Y : y=rhoExt (baseΩ a) x := by
    have nr : ¬ (a < x ∧ x∈range upsilon) := by
      intro H
      rw [(choose_none_iff ..).2 (.inl H)] at Pick
      contradiction
    have w1 : j+1≠1 := by omega
    have x1 : x≠1 := by
      intro H
      rw [(choose_none_iff ..).2 (.inr (.inr ⟨w1,H⟩))] at Pick
      contradiction
    unfold choose at Pick
    rw [if_neg nr,if_neg w1,if_neg x1] at Pick
    split at Pick
    · rw [if_neg (fun H => Sub'.ne H.1)] at Pick
      cases Pick
    · exact (Next.kappa.inj (Option.some.inj Pick)).symm
  let dc := (trackingPair refs y).total+gap
  have dep : fixedDepth c.rows=some dc := by
    have E := (edge_current G.1.1 il ih jl jh).1
    have md := G.2.1 i j il ih jl jh
    rw [X] at E md
    unfold fixedDepth chainDepth
    rw [len]
    dsimp only
    rw [W,if_neg (by omega : ¬j+1≤1),mb,guardedMu,if_pos ⟨E,md⟩]
    dsimp only
    rw [last,if_pos Sub',Nat.add_sub_cancel]
    change some (nuDepth a x (tailValue fixedOps c.rows i j)
      (fun z => (trackingPair refs z).1) (fun z => (trackingPair refs z).2))=_
    rw [nuDepth,← Y]
  have Dshape : d.rows=c.rows++[[y]] := Option.some.inj (D.symm.trans (by rw [ec,N]; rfl))
  obtain ⟨dd,depth,b⟩ := maximal_kappa_value_depth c d G nz Td N D
  rw [Dshape,appended_head_after_wide c.nonempty [y] big,len,W,Nat.add_sub_cancel] at b
  have newTotal : value fixedOps d.rows+dd=old+(trackingPair refs y).total := by simpa only [Dshape] using b
  refine ⟨dc,dd,dep,depth,?_,?_⟩
  · change value fixedOps d.rows+dd+gap=old+((trackingPair refs y).total+gap)
    rw [newTotal,add_assoc]
  · intro chi
    have χ : chiExt (baseΩ a) x=0 := chi
    have ae := (edge_current G.1.1 il ih jl jh).1
    have md := G.2.1 i j il ih jl jh
    rw [X] at ae md
    have bound := tailCritical_global (z:=x) ae md
    rw [tailCritical,if_pos Sub',if_pos χ,← Y] at bound
    have c1 : y+1 ≤ globalLambda a :=
      Order.lt_add_one_iff.1 (((add_lt_add_iff_left y).2 (one_lt_of_eps ae)).trans_le bound)
    obtain ⟨l,L,A⟩ := (refs_admissibility c G.1 G.2.1 i il ih).2 j jl jh
    change Anchored l refs (endpoint c.rows i j) at A
    rw [X] at A
    have uEq : nth c.rows i j=u := by simp [shape,i,j,nth,entryAt]
    have mU := actual_operand_mem c il ih jl jh.le
    rw [uEq] at mU
    have rp := List.mem_of_getElem? (row_lookup il ih)
    have un := (good_regular c G.1 nz).pos _ rp _ mU
    have ac : a < ω₁ := (tEnd_le un).trans_lt (G.2.2 _ rp _ mU)
    obtain ⟨S,base,C⟩ := Scope.ofAnchor L A ac
    change S.stack.base=a at base
    have R : refs≠[] := by change rs c.rows i j≠[]; rw [rs_append il jl jh.le]; simp
    have Cap : y+1 ≤ S.stack.cap := by rw [C,ceiling,if_neg (one_lt_of_eps ae).ne']; exact c1
    have Ins : y+1 < infOp S.stack.base := by
      refine (Cap.trans (stack_cap_le_inf S.legal)).lt_of_ne ?_
      intro E
      have p := opow_infOp (S.stack.baseE S.legal)
      have U : IsSuccLimit (infOp S.stack.base) :=
        isSuccLimit_of_isPrincipal_add (one_lt_of_eps p) (principal_of_eps p)
      rw [← E] at U
      exact not_isSuccLimit_add_one y U
    have yn := (kappa_positive_countable c G nz N).1
    have κ1 := scope_kappa_succ_exact S yn Cap Ins
    have base1 : 1 < tailValue fixedOps c.rows i j :=
      (nonfinal_tail_is_eval c G T nz il ih jl jh).symm ▸ scope_eval_gt_one S R (base.symm ▸ ae)
    let mid := c.rows++[[y+1]]
    have mv : value fixedOps mid=old+((trackingPair refs y).total+1) := by
      have le : mid.length=i+1 := by simp [mid,len]
      have w1 : (rowAt mid (i+1)).length=1 := by simp [mid,len,rowAt]
      have rw0 : rowAt mid i=rowAt c.rows i := rowAt_append [[y+1]] il ih
      have e := appended_head_after_wide c.nonempty [y+1] big
      rw [len,W,Nat.add_sub_cancel] at e
      unfold value
      rw [le,w1]
      obtain ⟨k,kk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
      have oldAt : valueAt fixedOps mid k.succ (rowAt mid k.succ).length=old := by
        rw [← kk,rw0]
        exact (valueAt_append_rows fixedOps c.nonempty [[y+1]] ih _).trans
          (by change valueAt fixedOps c.rows i (rowAt c.rows i).length=valueAt fixedOps c.rows c.rows.length (rowAt c.rows c.rows.length).length; rw [len])
      rw [kk,valueAt,oldAt]
      change old+fixedOps.kappa (ers mid (k.succ+1) 1) (nth mid (k.succ+1) 1)=_
      rw [← kk]
      have W' : nth mid (i+1) 1=y+1 := by simp [mid,len,nth,entryAt]
      rw [e,W',κ1]
    have G0 : gap=tailValue fixedOps c.rows i j := by simp [gap,χ]
    change value fixedOps d.rows+dd < value fixedOps (c.rows++[[rhoExt (baseΩ a) x+1]]) ∧
      value fixedOps (c.rows++[[rhoExt (baseΩ a) x+1]]) < old+dc
    rw [← Y]
    change value fixedOps d.rows+dd < value fixedOps mid ∧ value fixedOps mid < old+dc
    rw [newTotal,mv]
    constructor
    · exact (add_lt_add_iff_left _).2 (lt_add_one _)
    · unfold dc
      rw [G0]
      exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 base1)

theorem full_380_4a (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (Td : Tracking d) (p : Grid) (pre : List O) (u v : O)
    (shape : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (D : ec c=some d.rows) (χ : chiExt (baseΩ (tEnd u)) (tEnd v)=0) :
    let middle := c.rows++[[rhoExt (baseΩ (tEnd u)) (tEnd v)+1]]
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd < value fixedOps middle ∧ value fixedOps middle < value fixedOps c.rows+dc := by
  cases N : indexOf c with
  | none => simp [ec,N] at D
  | some step =>
    cases step with
    | nu y => exact chi_zero_nu_middle_separator c d G T nz p pre u v y shape Sub N D χ
    | kappa y =>
      obtain ⟨dc,dd,C,E,_,F⟩ := submaximal_kappa_exact c d G T nz Td p pre u v y shape Sub N D
      exact ⟨dc,dd,C,E,F χ⟩

theorem full_380_4b (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (Td : Tracking d) (p : Grid) (pre : List O) (u v : O)
    (shape : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (D : ec c=some d.rows) (χ : chiExt (baseΩ (tEnd u)) (tEnd v)=1) :
    let out := maximalTracking c G T
    CriticalAt out.2.rows (p.length,pre.length) ∧
      (∃ e : IndexChain, maxplus c G=(out.1+1,e.rows) ∧ Rejection e.rows (p.length,pre.length) ∧ ¬ Tracking e) ∧
      ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
        value fixedOps d.rows+dd=value fixedOps c.rows+dc := by
  obtain ⟨A,B⟩ := critical_at_last_and_rejected_maxplus c G T (submaximal_chi_one_critical_last c G p pre u v shape Sub χ)
  refine ⟨A,B,?_⟩
  cases N : indexOf c with
  | none => simp [ec,N] at D
  | some step =>
    cases step with
    | nu y => exact submaximal_nu_chi_one_conserves c d G T nz p pre u v y shape Sub N D χ
    | kappa y =>
      obtain ⟨dc,dd,C,E,F,_⟩ := submaximal_kappa_exact c d G T nz Td p pre u v y shape Sub N D
      exact ⟨dc,dd,C,E,by simpa [χ] using F⟩

#print axioms submaximal_kappa_exact
#print axioms full_380_4a
#print axioms full_380_4b
end
end LogicUnity.CrossRepo.Wilken2021W201FullSubmaximalKappa
