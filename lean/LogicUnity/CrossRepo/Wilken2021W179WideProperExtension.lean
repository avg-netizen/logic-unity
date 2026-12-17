import LogicUnity.CrossRepo.Wilken2021W178LastTrackingDepth
import LogicUnity.CrossRepo.Wilken2021W171TerminalWideDepthAudit
namespace LogicUnity.CrossRepo.Wilken2021W179WideProperExtension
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
noncomputable section
private theorem segment_one_le (s : Segment) : segLE (upsilonSeg 1) s := by
  have one : (1:O) < upsilon 1 := by rw [upsilon_one]; exact lt_infOp (.inl rfl)
  rw [upsilonSeg_eq_zero_iff.2 one]
  change toLex ((0:O),(0:ℕ)) ≤ toLex s
  exact bot_le

private theorem append_one_segmented (c d : IndexChain) (K : KappaNuUpsilon c)
    (positive : firstVal c.rows ≠ upsilon (initialSegment c.rows).1)
    (nz : c.rows≠[[0]]) (D : d.rows=c.rows++[[1]]) : Segmented d := by
  have ir : initialSegment d.rows=initialSegment c.rows := by rw [D]; exact initial_append c.nonempty [[1]]
  have fr : firstVal d.rows=firstVal c.rows := by
    rw [D]
    cases C : c.rows with
    | nil => exact (c.nonempty C).elim
    | cons => rfl
  have raw : headSegments d.rows.tail=headSegments c.rows.tail++[upsilonSeg 1] := by
    rw [D]
    cases C : c.rows with
    | nil => exact (c.nonempty C).elim
    | cons => simp [headSegments,headVal]
  have ass : headSegments (assoc d.rows).tail=headSegments (assoc c.rows).tail++[upsilonSeg 1] := by
    rw [D]
    cases C : c.rows with
    | nil => exact (c.nonempty C).elim
    | cons => simp [headSegments,headVal,assoc,tEnd_one]
  obtain ⟨lo,hi,_,zero,hr,ha⟩ := K.2.1
  refine ⟨ir.symm ▸ fr.symm ▸ lo,ir.symm ▸ fr.symm ▸ hi,?_,.inr ?_,?_,?_⟩
  ·
    rw [fr,ir]
    intro bad
    exact (positive bad).elim
  · intro r R v V
    rw [D] at R
    rcases List.mem_append.1 R with R|R
    · exact (zero.resolve_left nz) r R v V
    · rw [List.mem_singleton.1 R,List.mem_singleton] at V
      simp [V]
  ·
    rw [ir,raw,← List.cons_append]
    apply List.pairwise_append.2
    refine ⟨hr,by simp,?_⟩
    intro a _ b B
    rw [List.mem_singleton.1 B]
    exact segment_one_le a
  ·
    rw [ir,ass,← List.cons_append]
    apply List.pairwise_append.2
    refine ⟨ha,by simp,?_⟩
    intro a _ b B
    rw [List.mem_singleton.1 B]
    exact segment_one_le a

theorem append_one_tracking (c : IndexChain) (T : Tracking c)
    (positive : firstVal c.rows ≠ upsilon (initialSegment c.rows).1)
    (nz : c.rows≠[[0]]) (C : 1 < critical c.rows c.rows.length)
    (ne : (maxBase c.rows c.rows.length).value < lastEnd c.rows c.rows.length →
      IsEps (lastEnd c.rows c.rows.length) → (1:O)≠lastEnd c.rows c.rows.length) :
    ∃ d : IndexChain, d.rows=c.rows++[[1]] ∧ Tracking d ∧ ProperPrefix c.rows d.rows := by
  let d : IndexChain := ⟨c.rows++[[1]],by simp,by
    intro r R
    rcases List.mem_append.1 R with R|R
    · exact c.nonemptyRow r R
    · rw [List.mem_singleton.1 R]; simp⟩
  have K := (tracking_iff c).1 T |>.1
  refine ⟨d,rfl,.intro d ⟨?_,append_one_segmented c d K positive nz rfl,
      kappa_append_of_bound c.nonempty 1 K.2.2 C ne⟩ ?_ ?_,parent_prefix c (.kappa 1)⟩
  · intro r hr
    rcases List.mem_append.1 hr with m | m
    · exact K.1 r m
    · rw [List.mem_singleton.1 m]; simp
  · intro q Q
    rcases prefix_kappa_cases c.rows 1 Q with E|F
    · have eq : q=c := by cases q; cases c; cases E; rfl
      exact eq.symm ▸ T
    · exact tracking_prefix T F
  · intro _ p H E
    obtain ⟨u,v,U,V,_⟩ := H.1.1
    obtain ⟨r,L,J⟩ := dom_iff_row.1 (show (p.1,p.2+1)∈dom d.rows from by
      change (entryAt _ _ _).isSome=true; rw [V]; rfl)
    have i := (List.getElem?_eq_some_iff.1 L).choose
    have rE : rowAt d.rows (p.1+1)=r := by simp [rowAt,L]
    have dK : NuRegularRows d.rows := by
      intro a H
      rcases List.mem_append.1 H with m | m
      · exact K.1 a m
      · rw [List.mem_singleton.1 m]; simp
    have e := (edge_current dK (i:=p.1+1) (j:=p.2+1) (by omega) (by omega) (by omega) (rE.symm ▸ J)).1
    have Z : endpoint d.rows d.rows.length 1=1 := by
      dsimp [d]
      simp [endpoint,nth,entryAt,tEnd_one]
    rw [← E,Z] at e
    exact (lt_irrefl _) (one_lt_of_eps e)

theorem wide_proper_extension (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (W : 1 < (rowAt c.rows c.rows.length).length) :
    ∃ d : IndexChain, d.rows=c.rows++[[1]] ∧ Tracking d ∧ ProperPrefix c.rows d.rows := by
  let g := c.rows
  let i := g.length
  let w := (rowAt g i).length
  let a := (maxBase g i).value
  let x := lastEnd g i
  change 1 < w at W
  have gl : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have nz : c.rows≠[[0]] := by
    intro Z
    have H : 1 < (rowAt c.rows c.rows.length).length := W
    simp [Z,rowAt] at H
  have positive : firstVal g ≠ upsilon (initialSegment g).1 := by
    intro E
    obtain ⟨y,Y⟩ := G.1.2.1.2.2.1 E
    have H : 1 < (rowAt c.rows c.rows.length).length := W
    simp [Y,rowAt] at H
  have ae : IsEps a := wide_base_eps G.1.1 gl le_rfl W
  have a1 := one_lt_of_eps ae
  have MD : ¬ IsLimitUpsilonRoot a := by
    change ¬ IsLimitUpsilonRoot (baseAt g i w).value
    rw [base_previous_column _ _ _ W]
    have wl : 1 ≤ w-1 := by omega
    have wh : w-1 < w := by omega
    exact G.2.1 i (w-1) gl le_rfl wl wh
  have Hrow : rowAt g i ∈ g := List.mem_of_getElem? (row_lookup gl le_rfl)
  have hn : rowAt g i≠[] := by intro E; simp [w,E] at W
  have hlast : (rowAt g i).getLastD 0 ∈ rowAt g i := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast hn,Option.getD_some]
    exact List.getLast_mem hn
  have xp : IsAddPrincipal x := tEnd_spec ((good_regular c G.1 nz).pos _ Hrow _ hlast)
  have LL := lambda_bounds ae MD
  apply append_one_tracking c T positive nz ?_ ?_
  · change 1 < critical g i
    unfold critical tailCritical
    rw [if_neg (not_le.2 W)]
    change 1 < (if x < segmentMu a then _ else _)
    split
    · rename_i sub
      split
      · exact a1.trans_le le_add_self
      · rename_i n0
        have ci : chiExt (baseΩ a) x=1 := by
          have I : x < infOp a := sub.trans_le (segmentMu_le_inf ae MD)
          rw [chiExt_of_ne I.ne] at n0 ⊢
          have hh := chi_le_one (Ω := baseΩ a) x
          omega
        have I : x < infOp a := sub.trans_le (segmentMu_le_inf ae MD)
        have H := (critical_rho_transport ae xp I ci).1
        have y0 : rhoExt (baseΩ a) x≠0 := by
          intro E
          rw [E] at H
          have Z : tEnd (0:O)=0 := by
            have no : ¬∃ a b, IsLastSplit a b (0:O) := by
              rintro ⟨k,b,H⟩
              have le : b≤k+b := le_add_self
              rw [← H.1] at le
              exact H.2.2.1 (le_antisymm le zero_le)
            simp [tEnd,lastSplit,no]
          rw [Z] at H
          exact not_lt_bot H
        have L : (1:O) < rhoExt (baseΩ a) x := (a1.trans H).trans_le (tEnd_le y0)
        exact L.trans_le le_self_add
    · exact a1.trans_le (LL.1.trans le_self_add)
  · intro L _
    exact (a1.trans L).ne

theorem stopped_example_proper :
    ∃ d : IndexChain, d.rows=sample.rows++[[1]] ∧ Tracking d ∧ ProperPrefix sample.rows d.rows :=
  wide_proper_extension sample sample_guarded sample_tracking (by decide)

#print axioms stopped_example_proper
#print axioms append_one_tracking
#print axioms wide_proper_extension
end
end LogicUnity.CrossRepo.Wilken2021W179WideProperExtension
