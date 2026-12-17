import LogicUnity.CrossRepo.Wilken2021W213MaximalPathStrict
namespace LogicUnity.CrossRepo.Wilken2021W214ArbitraryPathReduction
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

open LogicUnity.CrossRepo.Wilken2021W213MaximalPathStrict
open LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination (correctedRun)
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
noncomputable section

def guardedEdge (c d : IndexChain) : Prop :=
  ∃ q : Next, d.rows=append c.rows q

def StrictNonmaxEnvelope (admitted : IndexChain → Prop) : Prop :=
  ∀ c d : IndexChain, GuardedRegular c → Tracking c → c.rows≠[[0]] →
    GuardedRegular d → Tracking d → admitted c →
    guardedEdge c d → ec c≠some d.rows →
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd < value fixedOps c.rows+dc

/-- Flags exactly the presence of a nonmaximal edge; admissibility is needed
only at the source of those edges, not at intervening maximal edges. -/
inductive CheckedPath (admitted : IndexChain → Prop) :
    IndexChain → IndexChain → ℕ → Bool → Prop where
  | nil (c) (G : GuardedRegular c) (T : Tracking c) : CheckedPath admitted c c 0 false
  | cons {c b d n} (m again : Bool) (G : GuardedRegular c) (T : Tracking c)
      (nz : c.rows≠[[0]]) (Gb : GuardedRegular b) (Tb : Tracking b)
      (edge : guardedEdge c b) (sel : m=false ↔ ec c=some b.rows)
      (side : m=true → admitted c)
      (later : CheckedPath admitted b d n again) :
      CheckedPath admitted c d (n+1) (m || again)

theorem path_all_maximal_run {admitted : IndexChain → Prop} {c d : IndexChain} {n : ℕ}
    (H : CheckedPath admitted c d n false) :
    correctedRun n c.rows=some d.rows := by
  generalize Eq : false=flag at H
  induction H with
  | nil => rfl
  | @cons c b d n m again G T nz Gb Tb edge sel side later ih =>
    have flag0 : (m || again)=false := Eq.symm
    have m0 : m=false := by
      cases m with
      | false => rfl
      | true => change true=false at flag0; cases flag0
    have a0 : again=false := by simpa [m0] using flag0
    rw [correctedRun,stopZero_agrees nz,nextRows_eq_ec,sel.1 m0,Option.bind_some]
    exact ih a0.symm

theorem path_balance_from_nonmaximal {admitted : IndexChain → Prop}
    (N : StrictNonmaxEnvelope admitted) {c d : IndexChain} {n : ℕ} {flag : Bool}
    (H : CheckedPath admitted c d n flag) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd ≤ value fixedOps c.rows+dc ∧
      (flag=true → value fixedOps d.rows+dd < value fixedOps c.rows+dc) := by
  induction H with
  | nil c G T =>
    obtain ⟨dep,depEq⟩ := repaired_depth_defined c G T
    exact ⟨dep,dep,depEq,depEq,le_rfl,by simp⟩
  | @cons c b d n m again G T nz Gb Tb edge sel side later ih =>
    obtain ⟨db,dd,Db,Dd,tail,strictTail⟩ := ih
    cases m with
    | false =>
      have E := sel.1 rfl
      obtain ⟨dc,db',Dc,Db',gain⟩ := maximal_tracking_step_balance c b G T nz Tb E
      have same : db'=db := Option.some.inj (Db'.symm.trans Db)
      have head : value fixedOps b.rows+db≤value fixedOps c.rows+dc := by
        rw [same] at gain
        exact gain ▸ le_self_add
      refine ⟨dc,dd,Dc,Dd,tail.trans head,?_⟩
      intro h
      exact (strictTail h).trans_le head
    | true =>
      have ne : ec c≠some b.rows := fun h => Bool.noConfusion (sel.2 h)
      obtain ⟨dc,db',Dc,Db',head⟩ := N c b G T nz Gb Tb (side rfl) edge ne
      have same : db'=db := Option.some.inj (Db'.symm.trans Db)
      rw [same] at head
      exact ⟨dc,dd,Dc,Dd,tail.trans head.le,fun _ => tail.trans_lt head⟩

theorem arbitrary_path_380_6b_from_nonmaximal {admitted : IndexChain → Prop}
    (N : StrictNonmaxEnvelope admitted) {c d : IndexChain} {n : ℕ} {flag : Bool}
    (H : CheckedPath admitted c d n flag) (G : GuardedRegular c) (T : Tracking c)
    (Td : Tracking d) (nz : c.rows≠[[0]]) (p : Grid) (pre : List O) (u v : O)
    (S : c.rows=p++[pre++[u,v]]) (Sub : tEnd v < segmentMu (tEnd u)) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd≤value fixedOps c.rows+dc ∧
      value fixedOps d.rows<value fixedOps c.rows+dc := by
  obtain ⟨dc,dd,Dc,Dd,B,C⟩ := path_balance_from_nonmaximal N H
  refine ⟨dc,dd,Dc,Dd,B,?_⟩
  cases flag with
  | true => exact (show value fixedOps d.rows≤value fixedOps d.rows+dd from le_self_add).trans_lt (C rfl)
  | false =>
    obtain ⟨d',D',V⟩ := strict_along_maximal_paths_380_6b c d G T Td nz p pre u v S Sub
      (path_all_maximal_run H)
    have same : d'=dc := Option.some.inj (D'.symm.trans Dc)
    rwa [same] at V

#print axioms path_all_maximal_run
#print axioms path_balance_from_nonmaximal
#print axioms arbitrary_path_380_6b_from_nonmaximal
end
end LogicUnity.CrossRepo.Wilken2021W214ArbitraryPathReduction

