import LogicUnity.CrossRepo.Wilken2021W205ExactCriticalTerminalDepth
namespace LogicUnity.CrossRepo.Wilken2021W206NoCriticalIterateValue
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
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
open LogicUnity.CrossRepo.Wilken2021W182NonterminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation
open LogicUnity.CrossRepo.Wilken2021W201FullSubmaximalKappa
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W174NoCriticalDepthRepair
open LogicUnity.CrossRepo.Wilken2021W186StrictNuLower
open LogicUnity.CrossRepo.Wilken2021W189SingletonNuConservation
open LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
open LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
open LogicUnity.CrossRepo.Wilken2021W203MaximalRunBalance
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval nuPrincipal)
noncomputable section
theorem epsilon_kappa_absorbed_by_depth {r : List O} (S : Scope r) {x : O}
    (e : IsEps x) (up : S.stack.base < x) (cap : x≤S.stack.cap) (inside : x < infOp S.stack.base) :
    (trackingPair r x).total=(trackingPair r x).2 := by
  obtain ⟨C,s,sx,sb,sr,sp⟩ := above_base_actual_state S up cap inside
  have eps : IsEps s.x := sx.symm ▸ e
  have sl : s.stack.base < s.x := by rw [sb,sx]; exact up
  let z := (epsilonCall s eps sl).dst
  let m := s.enter.μ
  let n := nuPrincipal s.enter.fullRefs m
  have H : s.enter.fullRefs=r++[x] := by
    change (segPrefix C.limit C.width++(s.stack.refs++[s.x]))=_
    rw [← List.append_assoc]
    change s.stack.fullRefs++[s.x]=_
    rw [sr,sx]
  have K : (trackingPair r x).1=eval s.enter.fullRefs :=
    (head_scope_code S (epsP₁₉ e) up.le cap (.inr ⟨up,e⟩)).2.trans (congrArg eval H.symm)
  have μP := (mu_principal_pos s eps sl).1
  have m1 := (mu_principal_pos s eps sl).2
  let Z : Scope s.enter.fullRefs := ⟨C,s.enter,s.enter_legal eps sl,rfl⟩
  have ZN : s.enter.fullRefs≠[] := by simp [H]
  have B : eval s.enter.fullRefs < n := by
    change eval s.enter.fullRefs < nuPrincipal s.enter.fullRefs m
    rw [← fixed_nu_principal ZN Z le_rfl μP m1]
    exact operator_nu_strict_base ⟨Z,ZN,le_rfl⟩ μP.2
  have P : IsAddPrincipal n := Wilken2021W25Evaluator.evalO_isAddPrincipal _
  have dep : (trackingPair r x).2=n+(localCountableFix z).total := by
    rw [sp]
    exact congrArg Prod.snd (fixed_epsilon (fun y h => (globalFix y (h.trans C.small)).2) s eps sl)
  change (trackingPair r x).1+(trackingPair r x).2=(trackingPair r x).2
  rw [K,dep,← add_assoc,P.1.add_eq_right B]

def initialContribution (g : Grid) : Option O :=
  let i := g.length
  let w := (rowAt g i).length
  let a := (maxBase g i).value
  let x := lastEnd g i
  if w≤1 then fixedDepth g else
    if x < segmentMu a then some ((trackingPair (rs g i (w-1)) (rhoExt (baseΩ a) x)).total)
    else fixedDepth g

theorem maximal_step_exact_contribution (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (Td : Tracking d) (D : ec c=some d.rows) :
    ∃ inc dd : O, initialContribution c.rows=some inc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd=value fixedOps c.rows+inc := by
  rcases last_row_shapes c with ⟨p,u,E⟩|⟨p,pre,u,v,E⟩
  · obtain ⟨dc,dd,C,F,H⟩ := full_380_4c c d G T nz Td D (.inl ⟨p,u,E⟩)
    refine ⟨dc,dd,?_,F,H⟩
    unfold initialContribution
    dsimp only
    rw [show (rowAt c.rows c.rows.length).length=1 by simp [E,rowAt],if_pos le_rfl,C]
  · let i := p.length+1
    let j := pre.length+1
    let a := tEnd u
    let x := tEnd v
    let refs := rs c.rows i j
    have len : c.rows.length=i := by simp [E,i]
    have W : (rowAt c.rows i).length=j+1 := by simp [E,i,j,rowAt,Nat.add_assoc]
    have il : 1 ≤ i := by simp [i]
    have jl : 1 ≤ j := by simp [j]
    have jh : j < (rowAt c.rows i).length := by rw [W]; omega
    have P : endpoint c.rows i j=a := by simp [E,i,j,a,endpoint,nth,entryAt]
    have Q : lastEnd c.rows i=x := by simp [E,i,x,lastEnd,rowAt]
    have B : (maxBase c.rows i).value=a := by
      change (baseAt c.rows i (rowAt c.rows i).length).value=_
      rw [base_previous_column _ _ _ (W.symm ▸ (by omega : 1 < j+1)),W,Nat.add_sub_cancel,P]
    have incEq : initialContribution c.rows =
        if x < segmentMu a then some ((trackingPair refs (rhoExt (baseΩ a) x)).total) else fixedDepth c.rows := by
      unfold initialContribution
      rw [len]
      dsimp only
      rw [W,if_neg (by omega : ¬j+1≤1),B,Q,Nat.add_sub_cancel]
    by_cases Sub : x < segmentMu a
    · have inc := incEq.trans (if_pos Sub)
      have big : 1 < (rowAt c.rows c.rows.length).length := by rw [len,W]; omega
      cases N : indexOf c with
      | none => simp [ec,N] at D
      | some step =>
        have Pick : choose (j+1) a x=some step := by
          change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value
            (lastEnd c.rows c.rows.length)=_ at N
          rwa [len,W,B,Q] at N
        cases step with
        | kappa y =>
          have Y : y=rhoExt (baseΩ a) x := by
            have nR : ¬(a < x ∧ x∈range upsilon) := by
              intro H
              rw [(choose_none_iff ..).2 (.inl H)] at Pick
              contradiction
            have x1 : x≠1 := by
              intro H
              rw [(choose_none_iff ..).2 (.inr (.inr ⟨(by omega : j+1≠1),H⟩))] at Pick
              contradiction
            unfold choose at Pick
            rw [if_neg nR,if_neg (by omega : j+1≠1),if_neg x1] at Pick
            split at Pick
            · rw [if_neg (fun H => Sub.ne H.1)] at Pick
              cases Pick
            · exact (Next.kappa.inj (Option.some.inj Pick)).symm
          have Dshape : d.rows=c.rows++[[y]] := Option.some.inj (D.symm.trans (by rw [ec,N]; rfl))
          obtain ⟨dd,depth,eq⟩ := maximal_kappa_value_depth c d G nz Td N D
          rw [Dshape,appended_head_after_wide c.nonempty [y] big,len,W,Nat.add_sub_cancel,Y] at eq
          exact ⟨_,dd,inc,depth,by simpa only [Dshape,Y] using eq⟩
        | nu y =>
          obtain ⟨_,dd,_,depth,_,eq,_⟩ := submaximal_nu_exact_loss c d G T nz p pre u v y E Sub N D
          obtain ⟨up,eps,nr,_⟩ := choose_nu_data Pick
          have ae := (edge_current G.1.1 il len.ge jl jh).1
          have md := G.2.1 i j il len.ge jl jh
          rw [P] at ae md
          have vU := actual_operand_mem c il len.ge jl jh.le
          have uEq : nth c.rows i j=u := by simp [E,i,j,nth,entryAt]
          rw [uEq] at vU
          have rm := List.mem_of_getElem? (row_lookup il len.ge)
          have u0 := (good_regular c G.1 nz).pos _ rm _ vU
          have ac := (tEnd_le u0).trans_lt (G.2.2 _ rm _ vU)
          obtain ⟨l,L,A⟩ := (refs_admissibility c G.1 G.2.1 i il len.ge).2 j jl jh
          change Anchored l refs (endpoint c.rows i j) at A
          rw [P] at A
          obtain ⟨S,Ba,C⟩ := Scope.ofAnchor L A ac
          change S.stack.base=a at Ba
          have cap : x≤S.stack.cap := by rw [C,ceiling,if_neg (one_lt_of_eps ae).ne']; exact epsilon_below_globalLambda ae eps up Sub.le md
          have inside : x < infOp S.stack.base := by rw [Ba]; exact Sub.trans_le (segmentMu_le_inf ae md)
          have rho : rhoExt (baseΩ a) x=x := rho_epsilon_exact ae eps up (inside.trans_eq (congrArg infOp Ba))
          have abs := epsilon_kappa_absorbed_by_depth S eps (Ba.trans_lt up) cap inside
          refine ⟨_,dd,inc,depth,?_⟩
          change value fixedOps d.rows+dd=value fixedOps c.rows+(trackingPair refs (rhoExt (baseΩ a) x)).total
          rw [rho,abs]
          exact eq
    · have H := (edge_current G.1.1 il len.ge jl jh).2
      have V := actual_operand_mem c il len.ge (j:=j+1) (by omega) (by rw [W])
      have vEq : nth c.rows i (j+1)=v := by simp [E,i,j,nth,entryAt]
      rw [P,vEq] at H
      rw [vEq] at V
      have v0 := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il len.ge)) _ V
      have Max : x=segmentMu a := ((tEnd_le v0).trans H).antisymm (le_of_not_gt Sub)
      obtain ⟨dc,dd,C,F,Eq⟩ := full_380_4c c d G T nz Td D (.inr ⟨p,pre,u,v,E,Max⟩)
      exact ⟨dc,dd,(incEq.trans (if_neg Sub)).trans C,F,Eq⟩

theorem nontrivial_maximal_total_exact (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (pos : 0 < (maximalTracking c G T).1) :
    let out := maximalTracking c G T
    ∃ inc dd : O, initialContribution c.rows=some inc ∧ fixedDepth out.2.rows=some dd ∧
      value fixedOps out.2.rows+dd=value fixedOps c.rows+inc := by
  let out := maximalTracking c G T
  have H := maximalTracking_spec c G T
  obtain ⟨n,ns⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have R := H.1
  rw [ns,correctedRun] at R
  cases X : stopZero c.rows with
  | none => simp [X] at R
  | some g =>
    obtain ⟨b,B,Gb⟩ := corrected_step c G X
    have nb : c.rows≠[[0]] := by intro Z; simp [Z,stopZero] at X
    have S : correctedRun n b.rows=some out.2.rows := by rwa [X,Option.bind_some,← B] at R
    have Tb := corrected_run_tracking_source b out.2 Gb H.2.1 S
    have D : ec c=some b.rows := by rwa [stopZero_agrees nb,nextRows_eq_ec,← B] at X
    obtain ⟨inc,db,C,Db,Q⟩ := maximal_step_exact_contribution c b G T nb Tb D
    obtain ⟨db',dd,Db',Dd,E⟩ := maximal_tracking_run_balance b out.2 Gb H.2.1 S
    have same : db'=db := Option.some.inj (Db'.symm.trans Db)
    have V : value fixedOps out.2.rows+dd=value fixedOps b.rows+db := by
      simpa [maximal_child_gap_zero c b G nb D,same] using E
    exact ⟨inc,dd,C,Dd,V.trans Q⟩

theorem no_critical_nontrivial_380_7b (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (no : ∀ p, ¬ CriticalAt c.rows p) (pos : 0 < (maximalTracking c G T).1) :
    let out := maximalTracking c G T
    fixedDepth out.2.rows=some 0 ∧ ∃ inc : O, initialContribution c.rows=some inc ∧
      value fixedOps out.2.rows=value fixedOps c.rows+inc := by
  have zero := corrected_no_critical_depth c G T no (.inl pos)
  obtain ⟨inc,dd,C,D,E⟩ := nontrivial_maximal_total_exact c G T pos
  have Q : dd=0 := Option.some.inj (D.symm.trans zero)
  exact ⟨zero,inc,C,by simpa [Q] using E⟩

#print axioms epsilon_kappa_absorbed_by_depth
#print axioms maximal_step_exact_contribution
#print axioms nontrivial_maximal_total_exact
#print axioms no_critical_nontrivial_380_7b
end
end LogicUnity.CrossRepo.Wilken2021W206NoCriticalIterateValue
