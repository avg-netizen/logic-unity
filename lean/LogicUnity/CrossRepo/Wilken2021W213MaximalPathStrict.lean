import LogicUnity.CrossRepo.Wilken2021W212WideKappaParentBound
namespace LogicUnity.CrossRepo.Wilken2021W213MaximalPathStrict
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
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination (correctedRun)
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification (stack_last_full)
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure (fullrefs_order)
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
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier

open LogicUnity.CrossRepo.Wilken2021W207StoppedMaximalFormula
open LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W184NamedRootRoof
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W90CountablePrincipalAssignment (tsExt_bounded)
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa (fixed_kappa_global)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain

open LogicUnity.CrossRepo.Wilken2021W209RejectedNuSibling
open LogicUnity.CrossRepo.Wilken2021W208NonmaximalEnvelope
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap

open LogicUnity.CrossRepo.Wilken2021W196RepairedScopeErasure (intrinsic_cut)
open LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection (virtual_state_is_global)
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair (valid_kappa_smaller)
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation (public_pair_from_any_state)
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa (tracking_kappa_positive)
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail (global_nat scope_nat)

open LogicUnity.CrossRepo.Wilken2021W210KappaSibling
open LogicUnity.CrossRepo.Wilken2021W211KappaPrincipalRays
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail (global_nat scope_nat)
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification (stack_last_full)
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure (fullrefs_order)

open LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
open LogicUnity.CrossRepo.Wilken2021W194ChiOneCriticalExtension
open LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
open LogicUnity.CrossRepo.Wilken2021W203MaximalRunBalance
open LogicUnity.CrossRepo.Wilken2021W205ExactCriticalTerminalDepth
open LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination (correctedRun)
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W174NoCriticalDepthRepair
noncomputable section

private theorem tEnd_at_zero : tEnd (0:O)=0 := by
  have no : ¬∃ a b, IsLastSplit a b (0:O) := by
    rintro ⟨a,b,H⟩
    have h : b≤a+b := le_add_self
    rw [← H.1] at h
    exact H.2.2.1 (le_antisymm h zero_le)
  simp [tEnd,lastSplit,no]

private theorem nz_at_mark (c : IndexChain) {p : Pos} (H : CriticalAt c.rows p) :
    c.rows≠[[0]] := by
  intro eq
  obtain ⟨u,v,U,V,_⟩ := H.1.1
  obtain ⟨r,R,j⟩ := dom_iff_row.1 (show (p.1,p.2+1)∈dom c.rows from by
    change (entryAt _ _ _).isSome=true; rw [V]; rfl)
  have I := (List.getElem?_eq_some_iff.1 R).choose
  rw [eq] at I R
  have i : p.1=0 := by simp at I; omega
  rw [i] at R
  have F : r=[0] := by simpa using R.symm
  rw [F] at j
  simp at j

theorem critical_last_depth_positive (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (M : NoTrackingChild c) {p : Pos} (P : CriticalAt c.rows p) :
    ∃ dd : O, fixedDepth c.rows=some dd ∧ 0<dd := by
  have nz := nz_at_mark c P
  obtain ⟨_,y,d,_,E,_,_,N,_,_,_⟩ := last_tracking_exact_child c G T M P
  obtain ⟨q,z,dd,_,Q,_,_,depth,term,_⟩ := last_tracking_depth_exact c d G T nz E N
  obtain ⟨u,v,U,V,_⟩ := Q.1.1
  obtain ⟨r,R,j⟩ := dom_iff_row.1 (show (q.1,q.2+1)∈dom c.rows from by
    change (entryAt _ _ _).isSome=true; rw [V]; rfl)
  have I := (List.getElem?_eq_some_iff.1 R).choose
  have row : rowAt c.rows (q.1+1)=r := by simp [rowAt,R]
  have tv := nonfinal_tail_is_eval c G T nz (i:=q.1+1) (j:=q.2+1)
    (by omega) (by omega) (by omega) (row.symm ▸ j)
  have pos := (Wilken2021W25Evaluator.evalO_isAddPrincipal (rs c.rows (q.1+1) (q.2+1))).2.bot_lt
  refine ⟨dd,depth,pos_iff_ne_zero.2 (fun h => ?_)⟩
  rw [h,tEnd_at_zero,tv] at term
  exact pos.ne' term.symm

theorem corrected_run_value_nondecreasing (c d : IndexChain) (G : GuardedRegular c) (Td : Tracking d)
    {n : ℕ} (E : correctedRun n c.rows=some d.rows) :
    value fixedOps c.rows≤value fixedOps d.rows := by
  induction n generalizing c with
  | zero =>
    have R : c.rows=d.rows := Option.some.inj E
    rw [R]
  | succ n ih =>
    cases A : stopZero c.rows with
    | none => simp [correctedRun,A] at E
    | some g =>
      have nz : c.rows≠[[0]] := by
        intro h
        simp [stopZero,h] at A
      obtain ⟨b,B,Gb⟩ := corrected_step c G A
      have R : correctedRun n b.rows=some d.rows := by rwa [correctedRun,A,Option.bind_some,← B] at E
      have Ec : ec c=some b.rows := by rwa [stopZero_agrees nz,nextRows_eq_ec,← B] at A
      have Tb := corrected_run_tracking_source b d Gb Td R
      have bp : ProperPrefix c.rows b.rows := by
        cases k : indexOf c with
        | none => simp [ec,k] at Ec
        | some z =>
          have eq : append c.rows z=b.rows := by simpa [ec,k] using Ec
          exact eq ▸ parent_prefix c z
      have b0 : b.rows≠[[0]] := by
        intro h
        cases z : indexOf c with
        | none => simp [ec,z] at Ec
        | some k =>
          have eq : append c.rows k=b.rows := by simpa [ec,z] using Ec
          have n := append_one c.nonempty k
          rw [eq,h] at n
          have p : 0<c.rows.flatten.length := by
            obtain ⟨r,H⟩ := List.exists_mem_of_ne_nil c.rows c.nonempty
            exact List.length_pos_iff.2 (fun e => c.nonemptyRow r H (List.flatten_eq_nil_iff.1 e r H))
          change 1=c.rows.flatten.length+1 at n
          omega
      exact (proper_prefix_value_strict c b Gb Tb b0 bp).le.trans (ih b Gb R)

private theorem chi_zero_step_gap_positive (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v : O)
    (S : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    (χ : chiExt (baseΩ (tEnd u)) (tEnd v)=0) :
    0<stepGap c.rows := by
  let i := p.length+1
  let j := pre.length+1
  have len : c.rows.length=i := by simp [S,i]
  have W : (rowAt c.rows i).length=j+1 := by simp [S,i,j,rowAt,Nat.add_assoc]
  have last : lastEnd c.rows i=tEnd v := by simp [S,i,lastEnd,rowAt]
  have a : (maxBase c.rows i).value=tEnd u := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [base_previous_column _ _ _ (W.symm ▸ (by dsimp [j]; omega : 1 < j+1)),W,Nat.add_sub_cancel]
    simp [S,i,j,endpoint,nth,entryAt]
  have tv := nonfinal_tail_is_eval c G T nz (i:=i) (j:=j)
    (by simp [i]) len.ge (by simp [j]) (by rw [W]; omega)
  unfold stepGap
  rw [len]
  dsimp only
  rw [W,if_neg (by dsimp [j]; omega : ¬j+1≤1),a,last,if_pos Sub,χ,Nat.sub_zero,Nat.cast_one,one_mul,Nat.add_sub_cancel,tv]
  exact (Wilken2021W25Evaluator.evalO_isAddPrincipal _).2.bot_lt

theorem strict_along_maximal_paths_380_6b (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (Td : Tracking d) (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v : O)
    (S : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u))
    {n : ℕ} (E : correctedRun n c.rows=some d.rows) :
    ∃ dc : O, fixedDepth c.rows=some dc ∧ value fixedOps d.rows<value fixedOps c.rows+dc := by
  let out := maximalTracking c G T
  have Spec := maximalTracking_spec c G T
  have LE : n≤out.1 := Spec.2.2 n d E Td
  have Tail : correctedRun (out.1-n) d.rows=some out.2.rows := by
    have H := Spec.1
    change correctedRun out.1 c.rows=some out.2.rows at H
    rw [← Nat.add_sub_of_le LE,corrected_add,E,Option.bind_some] at H
    exact H
  obtain ⟨d',deq,Gd⟩ := corrected_run_regular c G E
  have de : d'=d := by cases d'; cases d; cases deq; rfl
  rw [de] at Gd
  have m := corrected_run_value_nondecreasing d out.2 Gd Spec.2.1 Tail
  obtain ⟨dc,dd,Dc,Dd,B⟩ := maximal_tracking_run_balance c out.2 G Spec.2.1 Spec.1
  refine ⟨dc,Dc,m.trans_lt ?_⟩
  by_cases z : out.1=0
  · have rr := Spec.1
    change correctedRun out.1 c.rows=some out.2.rows at rr
    rw [z] at rr
    have eq : c.rows=out.2.rows := Option.some.inj rr
    have w : 1<(rowAt c.rows c.rows.length).length := by simp [S,rowAt]
    obtain ⟨e,dep,pos⟩ := wide_depth_positive c G T w
    have same : e=dc := Option.some.inj (dep.symm.trans Dc)
    rw [← eq,← same]
    exact lt_add_of_pos_right _ pos
  · by_cases chi : chiExt (baseΩ (tEnd u)) (tEnd v)=0
    · have gap := chi_zero_step_gap_positive c G T nz p pre u v S Sub chi
      change value fixedOps out.2.rows+dd+(if out.1=0 then 0 else stepGap c.rows)=value fixedOps c.rows+dc at B
      rw [if_neg z] at B
      exact ((le_self_add : value fixedOps out.2.rows≤value fixedOps out.2.rows+dd).trans_lt
        (lt_add_of_pos_right _ gap)).trans_eq B
    · have eps : IsEps (tEnd u) := by
        have A := (edge_current G.1.1 (i:=p.length+1) (j:=pre.length+1)
          (by omega) (by simp [S]) (by omega) (by simp [S,rowAt])).1
        simpa [S,endpoint,nth,entryAt] using A
      have LIM : ¬IsLimitUpsilonRoot (tEnd u) := by
        have A := G.2.1 (p.length+1) (pre.length+1)
          (by omega) (by simp [S]) (by omega) (by simp [S,rowAt])
        simpa [S,endpoint,nth,entryAt] using A
      have inI := Sub.trans_le (segmentMu_le_inf eps LIM)
      have C : chiExt (baseΩ (tEnd u)) (tEnd v)≤1 := by
        rw [chiExt_of_ne inI.ne]
        exact chi_le_one (tEnd v)
      have one : chiExt (baseΩ (tEnd u)) (tEnd v)=1 := by omega
      have P := submaximal_chi_one_critical_last c G p pre u v S Sub one
      have Q := (critical_invariant_corrected_run c G Spec.1 _).2 P
      obtain ⟨f,F,Gf⟩ := corrected_run_regular c G Spec.1
      have sameChain {a b : IndexChain} (eq : a.rows=b.rows) : a=b := by cases a; cases b; cases eq; rfl
      have fe : f=out.2 := sameChain F
      rw [fe] at Gf
      obtain ⟨b,Eb,Bb⟩ := critical_last_depth_positive out.2 Gf Spec.2.1
        (corrected_last_has_no_tracking_child Spec) Q
      have same : b=dd := Option.some.inj (Eb.symm.trans Dd)
      have L : value fixedOps out.2.rows+dd≤value fixedOps c.rows+dc := by
        exact B ▸ le_self_add
      exact (lt_add_of_pos_right _ (same ▸ Bb)).trans_le L

#print axioms critical_last_depth_positive
#print axioms corrected_run_value_nondecreasing
#print axioms strict_along_maximal_paths_380_6b
end
end LogicUnity.CrossRepo.Wilken2021W213MaximalPathStrict

