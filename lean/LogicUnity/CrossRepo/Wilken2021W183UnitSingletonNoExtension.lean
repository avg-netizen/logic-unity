import LogicUnity.CrossRepo.Wilken2021W182NonterminalSingletonDepth
import LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
namespace LogicUnity.CrossRepo.Wilken2021W183UnitSingletonNoExtension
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
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
noncomputable section
theorem unit_singleton_has_no_proper_extension (c : IndexChain)
    (W : (rowAt c.rows c.rows.length).length=1)
    (Eq : (unit c.rows c.rows.length).value=lastEnd c.rows c.rows.length)
    (_nz : c.rows≠[[0]]) :
    ¬ ∃ d : IndexChain, Tracking d ∧ ProperPrefix c.rows d.rows := by
  rintro ⟨d,T,⟨⟨i,j⟩,D,C,ne⟩⟩
  obtain ⟨r,R,J⟩ := dom_iff_row.1 D
  obtain ⟨I,R'⟩ := List.getElem?_eq_some_iff.1 R
  let p := d.rows.take i
  let q := d.rows.drop (i+1)
  have pl : p.length=i := by simp [p,min_eq_left I.le]
  have S : d.rows=(p++[r])++q := by
    conv_lhs => rw [← List.take_append_drop (i+1) d.rows,List.take_succ_eq_append_getElem I,R']
  have A : c.rows=p++[r.take (j+1)] := by simpa [indexPrefix,p,R] using C
  have J0 : j=0 := by
    have ww := W
    rw [A] at ww
    simp [rowAt,min_eq_left (show j+1≤r.length by omega)] at ww
    omega
  subst j
  have rn : r≠[] := by intro z; simp [z] at J
  obtain ⟨u,v,F⟩ := List.exists_cons_of_ne_nil rn
  have C0 : c.rows=p++[[u]] := by simp [A,F]
  have ci : c.rows.length=i+1 := by simp [C0,pl]
  have endc : lastEnd c.rows c.rows.length=tEnd u := by simp [C0,lastEnd,rowAt]
  have eqc : (unit c.rows (i+1)).value=tEnd u := by rwa [← ci,← endc]
  have U : unit d.rows (i+1)=unit c.rows (i+1) := by
    have M := unit_append (g:=p++[r]) (by simp) q (i:=i+1) (by omega) (by simp [pl])
    rw [← S] at M
    have H := same_head_unit p rn (by simp : ([u] : List O)≠[]) (by simp [F,headVal])
    rw [pl,← C0] at H
    exact M.trans H
  have dr : rowAt d.rows (i+1)=r := by simp [rowAt,R]
  have xt : endpoint d.rows (i+1) 1=tEnd u := by simp [endpoint,nth,entryAt,R,F]
  have K := (tracking_iff d).1 T |>.1
  cases v with
  | cons v vs =>
    have dw : 1 < (rowAt d.rows (i+1)).length := by simp [dr,F]
    have bad := K.2.2.1 (i+1) (by omega) (by omega) dw
    rw [U,eqc,xt] at bad
    exact (lt_irrefl _) bad
  | nil =>
    have fd : d.rows=c.rows++q := by rw [S,C0,F]
    have qn : q≠[] := by intro z; exact ne (by simp [fd,z])
    have nxt : i+1<d.rows.length := by
      rw [fd,List.length_append,ci]
      exact Nat.lt_add_of_pos_right (List.length_pos_iff.2 qn)
    have K' := (K.2.2.2 (i+1) (by omega) nxt).1
    have cr : critical d.rows (i+1)=1 := by
      unfold critical
      rw [dr,F,if_pos (by simp : ([u] : List O).length ≤ 1),U,eqc,xt,Ordinal.div_self,log_one_right,zero_add]
      have u0 : u≠0 := by
        have nd : d.rows≠[[0]] := by
          intro zero
          rw [zero] at nxt
          simp at nxt
        exact (good_regular d K nd).pos _ (List.mem_of_getElem? R) _ (by simp [F])
      exact (tEnd_spec u0).2
    rw [cr] at K'
    have de : d.rows≠[[0]] := by intro zero; rw [zero] at nxt; simp at nxt
    have RR := row_lookup (g:=d.rows) (i:=i+2) (by omega) (by omega)
    have rM : rowAt d.rows (i+2)∈d.rows := List.mem_of_getElem? RR
    have l := List.length_pos_iff.2 (d.nonemptyRow _ rM)
    have Z : nth d.rows (i+1+1) 1≠0 := by
      rw [show i+1+1=i+2 by omega,nth_current (by omega) (by omega) le_rfl l]
      exact (good_regular d K de).pos _ rM _ (List.getElem_mem _)
    exact K'.not_ge (one_le_iff_pos.2 Z.bot_lt)

theorem unit_singleton_zero_iff_no_extension (c : IndexChain) (G : GuardedRegular c)
    (W : (rowAt c.rows c.rows.length).length=1)
    (Eq : (unit c.rows c.rows.length).value=lastEnd c.rows c.rows.length)
    (nz : c.rows≠[[0]]) :
    fixedDepth c.rows=some 0 ↔ ¬ ∃ d : IndexChain, Tracking d ∧ ProperPrefix c.rows d.rows := by
  have U : (maxBase c.rows c.rows.length).value=(unit c.rows c.rows.length).value := by
    change (baseAt c.rows c.rows.length (rowAt c.rows c.rows.length).length).value = _
    rw [W]
    rfl
  have H : indexOf c=none := by
    change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=none
    rw [W,U,Eq]
    exact (choose_none_iff ..).2 (.inr (.inl ⟨rfl,rfl⟩))
  have S : nextRows c.rows=none := by rw [nextRows_eq_ec,ec,H]; rfl
  have D := terminal_positive_singleton_depth c G nz W S
  simp [D,unit_singleton_has_no_proper_extension c W Eq nz]

#print axioms unit_singleton_has_no_proper_extension
#print axioms unit_singleton_zero_iff_no_extension
end
end LogicUnity.CrossRepo.Wilken2021W183UnitSingletonNoExtension
