import LogicUnity.CrossRepo.Wilken2021W213MaximalPathStrict
namespace LogicUnity.CrossRepo.Wilken2021W215EpsilonBaseRay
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

open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification (stack_last_full)
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep (fullrefs_le_base)
open LogicUnity.CrossRepo.Wilken2021W212WideKappaParentBound
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth (depth_at_scope_base)
noncomputable section

theorem scope_principal_base_factor {r : List O} (S : Scope r) (R : r≠[]) {x : O}
    (P : IsAddPrincipal x) (L : S.stack.base < x) (C : x≤S.stack.cap)
    (I : x < infOp S.stack.base)
    (M : mnfHead x=S.stack.base) (W : 1<(mnfFactors x).length) :
    fixedOps.kappa r x=eval r * mnfTail x := by
  let s : State S.block := ⟨S.stack,x,S.legal,C,I⟩
  have H := congrArg Prod.fst (public_pair_from_any_state s)
  change fixedOps.kappa S.stack.fullRefs x=(localCountableFix s).1 at H
  rw [S.refs] at H
  rw [H,repaired_principal_cut s P]
  have F : S.block.floor<x := (S.stack.floor_le S.legal).trans_lt L
  have Q : S.stack.fullRefs.filter (fun b => decide (b<x))=r := by
    refine (List.filter_eq_self.2 (fun b hb => ?_)).trans S.refs
    exact decide_eq_true ((fullrefs_le_base S.legal hb).trans_lt L)
  have E : evalLast r=S.stack.base := by
    have E' := (congrArg List.getLast? S.refs).symm.trans
      (stack_last_full S.stack (S.refs.symm ▸ R))
    unfold evalLast
    rw [E']
    rfl
  change evalCut (activeCut S.stack x) x=_
  rw [activeCut,if_pos F,Q,evalCut,if_pos ⟨R,M.trans E.symm,W⟩]

theorem corollary_347_at_epsilon_scope_base {r : List O} (S : Scope r) (R : r≠[])
    (A : IsEps S.stack.base) (C : S.stack.base*ω≤S.stack.cap) :
    fixedOps.kappa r (S.stack.base*ω)=(trackingPair r S.stack.base).total*ω := by
  let a := S.stack.base
  change IsEps a at A
  change a*ω≤S.stack.cap at C
  have op : ω^(a+1)=a*ω := by rw [opow_add,opow_one,A]
  have P : IsAddPrincipal (a*ω) := by
    rw [← op]
    exact ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
  have L : a<a*ω := by simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 (epsP₁₉ A).2.bot_lt
  have I : a*ω < infOp a := by
    refine (C.trans (stack_cap_le_inf S.legal)).lt_of_ne ?_
    intro h
    have I := opow_infOp (S.stack.baseE S.legal)
    change IsEps (infOp a) at I
    have Z : a+1=a*ω := by
      have E : ω^(a+1)=ω^(a*ω) := op.trans (by exact h.trans (I.symm.trans (congrArg (fun z : O => ω^z) h.symm)))
      exact (show StrictMono (fun z : O => ω^z) from fun _ _ q => (opow_lt_opow_iff_right one_lt_omega0).2 q).injective E
    have ne : ¬IsSuccLimit (a+1) := not_isSuccLimit_add_one a
    exact ne (Z.symm ▸ h.symm ▸ isSuccLimit_of_isPrincipal_add (one_lt_of_eps I) (epsP₁₉ I).1)
  have m : mnfFactors (a*ω)=[a,ω] := by
    apply mnf_unique (mnf_normal _)
    · have Aω := omega0_le_of_opow_self A
      have W : IsMultPrincipal ω ∧ IsAddPrincipal ω :=
        ⟨⟨isPrincipal_mul_omega0,one_lt_omega0⟩,⟨isPrincipal_add_omega0,omega0_pos.ne'⟩⟩
      refine ⟨by simp [Aω],?_⟩
      intro x X
      simp at X
      rcases X with rfl|rfl
      · exact ⟨epsMult₁₉ A,epsP₁₉ A⟩
      · exact W
    · simpa using mnf_prod P
  have q := scope_principal_base_factor S R P L C I
    (by simp [mnfHead,m,a]) (by simp [m])
  have eb := scope_epsilon_base_value S R A
  have dp := depth_at_scope_base S
  change fixedOps.kappa r (a*ω)=(trackingPair r a).total*ω
  change (trackingPair r a).2=0 at dp
  change (trackingPair r a).1=eval r at eb
  rw [q,mnfTail,m]
  simp [Pair.total,eb,dp]

#print axioms scope_principal_base_factor
#print axioms corollary_347_at_epsilon_scope_base
end
end LogicUnity.CrossRepo.Wilken2021W215EpsilonBaseRay

