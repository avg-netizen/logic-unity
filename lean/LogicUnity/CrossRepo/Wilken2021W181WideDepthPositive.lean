import LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
namespace LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step log_notzero)
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
open LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
open LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
open LogicUnity.CrossRepo.Wilken2021W159CriticalMainLine
open LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W138KappaFullRegularity
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W171TerminalWideDepthAudit
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (queried)
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W179WideProperExtension
noncomputable section
private theorem end_zero : tEnd (0:O)=0 := by
  have no : ¬∃ a b, IsLastSplit a b (0:O) := by
    rintro ⟨k,b,H⟩
    have le : b≤k+b := le_add_self
    rw [← H.1] at le
    exact H.2.2.1 (le_antisymm le zero_le)
  simp [tEnd,lastSplit,no]

theorem wide_depth_positive (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (W : 1 < (rowAt c.rows c.rows.length).length) :
    ∃ dp : O, fixedDepth c.rows=some dp ∧ 0<dp := by
  let g := c.rows
  let i := g.length
  let w := (rowAt g i).length
  let j := w-1
  let a := (maxBase g i).value
  let x := lastEnd g i
  let r := rs g i j
  change 1 < w at W
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have ih : i ≤ g.length := le_rfl
  have jl : 1 ≤ j := by dsimp [j]; omega
  have jh : j < w := by dsimp [j]; omega
  have J : j+1=w := by dsimp [j]; omega
  have R := row_lookup il ih
  have nz : c.rows≠[[0]] := by
    intro z
    have H : 1 < (rowAt c.rows c.rows.length).length := W
    simp [z,rowAt] at H
  have wl : (rowAt g i)≠[] := c.nonemptyRow _ (List.mem_of_getElem? R)
  have base : a=endpoint g i j := by
    change (baseAt g i w).value=_
    rw [base_previous_column _ _ _ W]
  have last : x=endpoint g i (j+1) := by
    change tEnd ((rowAt g i).getLastD 0)=endpoint g i (j+1)
    rw [endpoint,nth_current il ih (by omega) (show j+1≤(rowAt g i).length from J.le)]
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast wl]
    simp [List.getLast_eq_getElem,J,w]
  obtain ⟨ae,mu⟩ := edge_current G.1.1 il ih jl jh
  have E : IsEps a := base ▸ ae
  have MD : ¬ IsLimitUpsilonRoot a := base ▸ G.2.1 i j il ih jl jh
  have an : 1<a := one_lt_of_eps E
  have oc : a < ω₁ := by
    rw [base,endpoint]
    rw [nth_current il ih jl jh.le]
    have M := List.getElem_mem (l := rowAt g i) (n := j-1) (by omega : j-1 < w)
    have H := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? R) _ M
    exact (tEnd_le H).trans_lt (G.2.2 _ (List.mem_of_getElem? R) _ M)
  have P : IsAddPrincipal x := by
    rw [last,endpoint,nth_current il ih (by omega) (show j+1≤(rowAt g i).length from J.le)]
    exact tEnd_spec ((good_regular c G.1 nz).pos _ (List.mem_of_getElem? R) _ (List.getElem_mem _))
  have above : x ≤ segmentMu a := by
    rw [base,last]
    have vn : nth g i (j+1)≠0 := by
      rw [nth_current il ih (by omega) (show j+1≤(rowAt g i).length from J.le)]
      exact (good_regular c G.1 nz).pos _ (List.mem_of_getElem? R) _ (List.getElem_mem _)
    exact (tEnd_le vn).trans mu
  obtain ⟨l,L,A⟩ := (refs_admissibility c G.1 G.2.1 i il ih).2 j jl jh
  have N : r≠[] := by change rs g i j≠[]; rw [rs_append il jl jh.le]; simp
  change Anchored l r (endpoint g i j) at A
  rw [← base] at A
  obtain ⟨B,bb,_⟩ := Scope.ofAnchor L A oc
  change B.stack.base=a at bb
  let k := fun y => (trackingPair r y).1
  let dp := fun y => (trackingPair r y).2
  let t := tailValue fixedOps g i j
  have calcDepth : fixedDepth c.rows =
      if x < segmentMu a then some (nuDepth a x t k dp)
      else some (k (globalLambda a) + dp (globalLambda a)) := by
    unfold fixedDepth chainDepth
    change (if w≤1 then _ else _) = _
    rw [if_neg W.not_ge,guardedMu,if_pos ⟨E,MD⟩]
    dsimp only
    change (if x < segmentMu a then some (nuDepth a x t k dp)
      else if x=segmentMu a then some (k (globalLambda a) + dp (globalLambda a)) else none) = _
    by_cases u : x < segmentMu a
    · rw [if_pos u,if_pos u]
    · have q : x=segmentMu a := above.antisymm (le_of_not_gt u)
      rw [if_neg u,if_neg u,if_pos q]
  rw [calcDepth]
  by_cases sub : x < segmentMu a
  · rw [if_pos sub]
    refine ⟨_,rfl,?_⟩
    have I : x < infOp a := sub.trans_le (segmentMu_le_inf E MD)
    have ci := chi_le_one (Ω := baseΩ a) x
    by_cases h : chiExt (baseΩ a) x=0
    · have tv : t=eval r := nonfinal_tail_is_eval c G T nz il ih jl jh
      unfold nuDepth
      rw [h,tv]
      simp only [Nat.sub_zero,Nat.cast_one,one_mul]
      exact (Wilken2021W25Evaluator.evalO_isAddPrincipal r).2.bot_lt.trans_le le_add_self
    · rw [chiExt_of_ne I.ne] at h
      have f : chiExt (baseΩ a) x=1 := by rw [chiExt_of_ne I.ne]; omega
      have z : rhoExt (baseΩ a) x ≠ 0 := by
        have Z := (critical_rho_transport E P I f).1
        intro e
        rw [e,end_zero] at Z
        exact not_lt_bot Z
      have su : x < B.stack.μ := by rw [stack_mu B.legal (B.refs.symm ▸ N),bb]; exact sub
      have Q := nu_query_scope B.legal su
      unfold queried at Q
      rw [bb] at Q
      have pos : 0 < k (rhoExt (baseΩ a) x) := tracking_kappa_positive (.inr ⟨B,N,.inl ⟨Q.1,Q.2.trans_eq (congrArg infOp bb.symm)⟩⟩) z
      unfold nuDepth
      exact pos.trans_le (le_self_add.trans le_self_add)
  · rw [if_neg sub]
    refine ⟨_,rfl,?_⟩
    have C : B.stack.cap=globalLambda a := by rw [stack_cap B.legal,bb,ceiling,if_neg an.ne']
    have nzl : globalLambda a≠0 := by
      rw [← C]
      exact (an.bot_lt.trans_le (bb ▸ stack_base_cap B.legal)).ne'
    have valid : ValidKappa r (globalLambda a) := by
      refine .inr ⟨B,N,?_⟩
      rw [← C]
      by_cases U : B.stack=.unit
      · exact .inr ⟨by rw [U]; rfl,U⟩
      · exact .inl ⟨le_rfl,B.stack.cap_lt B.legal U⟩
    exact (tracking_kappa_positive valid nzl).trans_le le_self_add

theorem wide_depth_zero_iff_no_extension (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (W : 1 < (rowAt c.rows c.rows.length).length) :
    fixedDepth c.rows=some 0 ↔ ¬ ∃ d : IndexChain, Tracking d ∧ ProperPrefix c.rows d.rows := by
  obtain ⟨dp,D,P⟩ := wide_depth_positive c G T W
  obtain ⟨d,_,Td,Pd⟩ := wide_proper_extension c G T W
  simp [D,P.ne',show ∃ d : IndexChain, Tracking d ∧ ProperPrefix c.rows d.rows from ⟨d,Td,Pd⟩]

#print axioms wide_depth_positive
#print axioms wide_depth_zero_iff_no_extension
end
end LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
