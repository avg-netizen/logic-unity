import LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
namespace LogicUnity.CrossRepo.Wilken2021W182NonterminalSingletonDepth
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
noncomputable section
theorem local_depth_positive {C : Block} (s : State C) (P : IsAddPrincipal s.x)
    (L : s.stack.base < s.x) : 0 < (localCountableFix s).2 := by
  by_cases e : IsEps s.x
  · have K := fixed_epsilon (fun y h => (globalFix y (h.trans C.small)).2) s e L
    unfold localCountableFix
    rw [K]
    change 0 < eval (s.enter.fullRefs++[s.enter.μ]) + _
    exact (Wilken2021W25Evaluator.evalO_isAddPrincipal _).2.bot_lt.trans_le le_self_add
  · let Q := current_quotient_guard
      (LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.reference_policy s.stack.bases
        (s.stack.bases_E s.legal)) (s.stack.baseE s.legal) (s.stack.countable_base s.legal) L s.inside P e
    let y := log ω (s.x/s.stack.base)
    let t := s.cut y Q.1
    have A : IsAddPrincipal s.stack.base := (s.stack.baseE s.legal).elim
      (fun h => h.symm ▸ ⟨isPrincipal_add_one,one_ne_zero⟩) epsP₁₉
    have Yn := log_notzero A P L
    have K := fixed_log (fun y h => (globalFix y (h.trans C.small)).2) s P L e
    unfold localCountableFix
    rw [K]
    change 0 < (localCountableFix t).1 + (localCountableFix t).2
    exact (local_kappa_positive t Yn).trans_le le_self_add

private theorem rootState_same_empty_base {r : List O} (S : Scope r) (R : r=[])
    {x : O} (Lo : S.stack.base < x) (U : x < infOp S.stack.base) (ct : x < ω₁) :
    (rootState x ct).stack.base=S.stack.base := by
  have Z := S.refs.trans R
  have un : S.stack=.unit := by
    cases h : S.stack with
    | unit => rfl
    | push p a => simp [h,Stack.fullRefs,Stack.refs] at Z
  have w : S.block.width=0 := by
    have z : segPrefix S.block.limit S.block.width=[] := (List.append_eq_nil_iff.1 Z).1
    have H := congrArg List.length z
    simpa [Wilken2021.segPrefix_length] using H
  have F : S.stack.base=max (upsilon S.block.limit) 1 := by
    rw [un]
    change S.block.floor=_
    simp [Block.floor,w]
  have zz : upsilonSeg x=(S.block.limit,0) := by
    apply upsilonSeg_unique S.block.valid
    · simpa using (le_max_left _ _ : upsilon S.block.limit ≤ max (upsilon S.block.limit) 1).trans
        (F.symm.trans_le Lo.le)
    · rw [F,← upsilon_add_one] at U
      simpa using U
  change (blockOf x ct).floor=S.stack.base
  simp [Block.floor,blockOf,zz,F]

theorem scope_depth_positive {r : List O} (S : Scope r) {x : O} (P : IsAddPrincipal x)
    (up : S.stack.base < x) (cap : x ≤ S.stack.cap) (inside : x < infOp S.stack.base) :
    0 < (trackingPair r x).2 := by
  by_cases empty : r=[]
  · have ct := inside.trans (infOp_lt_omega1 (S.stack.baseE S.legal) (S.stack.countable_base S.legal))
    have z := rootState_same_empty_base S empty up inside ct
    rw [trackingPair,if_pos empty,dif_pos ct,globalFix_unfold ct P.2]
    exact local_depth_positive (rootState x ct) P (z.symm ▸ up)
  · let s : State S.block := ⟨S.stack,x,S.legal,cap,inside⟩
    have A : s.stack.fullRefs=r := S.refs
    have N : s.stack.fullRefs≠[] := A.symm ▸ empty
    rw [← A,tracking_pair_from_state s N]
    exact local_depth_positive s P up

theorem nonterminal_singleton_depth_and_extension (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (W : (rowAt c.rows c.rows.length).length=1)
    (move : nextRows c.rows≠none) :
    (∃ dp : O, fixedDepth c.rows=some dp ∧ 0<dp) ∧
      ∃ d : IndexChain, Tracking d ∧ ProperPrefix c.rows d.rows := by
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have E : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have R : rowAt c.rows c.rows.length=r := by rw [E]; simp [rowAt]
  obtain ⟨u,t,e⟩ := List.exists_cons_of_ne_nil (c.nonemptyRow r (List.getLast_mem c.nonempty))
  have tail : t=[] := by rw [R,e] at W; simpa using W
  have Sh : c.rows=p++[[u]] := by rw [E,e,tail]
  let i := c.rows.length
  let a := (unit c.rows i).value
  let x := tEnd u
  have il : 1 ≤ i := List.length_pos_iff.2 c.nonempty
  have b : a ≤ x := by
    have G' : Good (p++[[u]]) := Sh ▸ good_regular c G.1 nz
    change (unit c.rows c.rows.length).value≤tEnd u
    rw [show c.rows.length=p.length+1 by simp [Sh],Sh]
    exact unit_le_initial_singleton p u G'
  have X : endpoint c.rows i 1=x := by simp [i,x,Sh,endpoint,nth,entryAt]
  have u0 : u≠0 := (good_regular c G.1 nz).pos [u] (by rw [Sh]; simp) u (by simp)
  have P : IsAddPrincipal x := tEnd_spec u0
  have ct : x < ω₁ := (tEnd_le u0).trans_lt (G.2.2 [u] (by rw [Sh]; simp) u (by simp))
  obtain ⟨⟨l,L,A⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 i il le_rfl).1
  obtain ⟨S,B,C⟩ := Scope.ofAnchor L A (b.trans_lt ct)
  have ycap : x ≤ S.stack.cap := X.symm ▸ cap.trans_eq C.symm
  have last : lastEnd c.rows i=x := by simp [i,Sh,x,lastEnd,rowAt]
  have mb : (maxBase c.rows i).value=a := by
    change (baseAt c.rows i (rowAt c.rows i).length).value=_
    rw [show (rowAt c.rows i).length=1 from W]
    rfl
  have ic : indexOf c=choose 1 a x := by
    change choose (rowAt c.rows i).length (maxBase c.rows i).value (lastEnd c.rows i) = choose 1 a x
    rw [show (rowAt c.rows i).length=1 from W,mb,last]
  have pick : choose 1 a x≠none := by
    intro z
    have N : indexOf c=none := ic.trans z
    exact move (by rw [nextRows_eq_ec,ec,N]; rfl)
  have bax : a<x := by
    refine b.lt_of_ne ?_
    intro h
    exact pick ((choose_none_iff ..).2 (.inr (.inl ⟨rfl,h⟩)))
  have noroot : x ∉ range upsilon := fun h => pick ((choose_none_iff ..).2 (.inl ⟨bax,h⟩))
  have inside : x < infOp S.stack.base := by
    refine (ycap.trans (stack_cap_le_inf S.legal)).lt_of_ne ?_
    intro eq
    apply noroot
    exact ⟨_,(upsilon_add_one (S.block.limit+(S.block.width:O))).trans
      ((S.stack.shared_inf S.legal).symm.trans eq.symm)⟩
  constructor
  · refine ⟨(trackingPair (rs c.rows i 0) x).2,?_,scope_depth_positive S P (B.symm ▸ bax) ycap inside⟩
    unfold fixedDepth chainDepth
    dsimp only
    rw [W,if_pos le_rfl,last]
  · have pos : firstVal c.rows ≠ upsilon (initialSegment c.rows).1 := fun q =>
      move (by rw [nextRows_eq_ec,ec,positive_initial_root_stop c G.1 nz q]; rfl)
    cases h : indexOf c with
    | none => exact (pick (ic.symm.trans h)).elim
    | some step =>
      cases step with
      | kappa y =>
        have yn := (kappa_positive_countable c G nz h).1
        have crit : critical c.rows i=log ω (x/a)+1 := by
          unfold critical
          rw [show (rowAt c.rows i).length=1 from W,if_pos le_rfl,X]
        have Y : y=log ω (x/a) := by
          rcases choose_kappa_data (ic.symm.trans h) with v | v
          · exact v.2.2
          · exact (v.1 rfl).elim
        have C1 : 1 < critical c.rows i := by
          rw [crit,← Y]
          exact (one_le_iff_pos.2 yn.bot_lt).trans_lt (lt_add_one _)
        obtain ⟨d,_,D,F⟩ := append_one_tracking c T pos nz C1
          (fun _ q => (one_lt_of_eps q).ne)
        exact ⟨d,D,F⟩
      | nu y =>
        have S' : ec c=some (append c.rows (.nu y)) := by rw [ec,h]; rfl
        have V : stopZero c.rows=some (append c.rows (.nu y)) := by
          rw [stopZero_agrees nz,nextRows_eq_ec]
          exact S'
        obtain ⟨d,D,Gd⟩ := corrected_step c G V
        have DV : ec c=some d.rows := D.symm ▸ S'
        have dw : (rowAt d.rows d.rows.length).length=2 := by
          rw [D,Sh,append_nu_form]
          simp [rowAt]
        have Td : Tracking d := (tracking_step_iff_guard c d G nz T DV).2 (by
          intro q
          omega)
        have Dp : ProperPrefix c.rows d.rows := D.symm ▸ parent_prefix c (.nu y)
        exact ⟨d,Td,Dp⟩

theorem nonterminal_singleton_zero_iff_no_extension (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (W : (rowAt c.rows c.rows.length).length=1) (move : nextRows c.rows≠none) :
    fixedDepth c.rows=some 0 ↔ ¬ ∃ d : IndexChain, Tracking d ∧ ProperPrefix c.rows d.rows := by
  obtain ⟨⟨dp,D,P⟩,H⟩ := nonterminal_singleton_depth_and_extension c G T nz W move
  simp [D,P.ne',H]

#print axioms local_depth_positive
#print axioms scope_depth_positive
#print axioms nonterminal_singleton_depth_and_extension
#print axioms nonterminal_singleton_zero_iff_no_extension
end
end LogicUnity.CrossRepo.Wilken2021W182NonterminalSingletonDepth
