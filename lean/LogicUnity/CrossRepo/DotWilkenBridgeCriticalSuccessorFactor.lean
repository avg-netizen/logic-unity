import LogicUnity.CrossRepo.Wilken2021W205ExactCriticalTerminalDepth
import LogicUnity.CrossRepo.DotWilkenBridgeDepthCone
namespace LogicUnity.CrossRepo.DotWilkenBridgeCriticalSuccessorFactor
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W110SingletonLogStep
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates terminates_of_step log_notzero)
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W154DominantCriticalFlag
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W155CriticalFrameRun
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
open LogicUnity.CrossRepo.Wilken2021W156InitializeCriticalFrame
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W158LastTrackingCritical
open LogicUnity.CrossRepo.Wilken2021W159CriticalMainLine
open LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W176CriticalReferenceRecovery
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W194ChiOneCriticalExtension
open LogicUnity.CrossRepo.Wilken2021W204CriticalRunValue
noncomputable section
open Wilken2021W205ExactCriticalTerminalDepth (last_tracking_depth_exact)
theorem critical_successor_factor (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {p : Pos} (P : CriticalAt c.rows p) :
    let out := maximalTracking c G T
    let q := indexPrefix c.rows p.1 (p.2+1)
    ∃ (dc dd y : O) (d : IndexChain),
      fixedDepth c.rows=some dc ∧ fixedDepth out.2.rows=some dd ∧
      value fixedOps out.2.rows+dd=value fixedOps c.rows+dc ∧
      value fixedOps c.rows+dc=value fixedOps (setLast q (nth c.rows (p.1+1) (p.2+2)+1)) ∧
      maxplus c G=(out.1+1,d.rows) ∧ d.rows=out.2.rows++[[y]] ∧
      Rejection d.rows p ∧ ¬ Tracking d ∧
      tEnd dd=tailValue fixedOps out.2.rows (p.1+1) (p.2+1) := by
  let out := maximalTracking c G T
  have L := maximalTracking_spec c G T
  obtain ⟨Qc,d,Z,Rej,Nt⟩ := critical_at_last_and_rejected_maxplus c G T P
  obtain ⟨r,F,Gr⟩ := corrected_run_regular c G L.1
  have rsame : r=out.2 := by
    have ex {a b : IndexChain} (E : a.rows=b.rows) : a=b := by cases a; cases b; cases E; rfl
    exact ex F
  rw [rsame] at Gr
  have zero : out.2.rows≠[[0]] := by
    intro E
    obtain ⟨u,v,U,V,_⟩ := Qc.1.1
    obtain ⟨r,R,j⟩ := dom_iff_row.1 (show (p.1,p.2+1)∈dom out.2.rows from by
      change (entryAt _ _ _).isSome=true; rw [V]; rfl)
    have H := (List.getElem?_eq_some_iff.1 R).choose
    rw [E] at H R
    have i : p.1=0 := by simp at H; omega
    rw [i] at R
    have R' : r=[0] := by simpa using R.symm
    rw [R'] at j
    simp at j
  have M := corrected_last_has_no_tracking_child L
  obtain ⟨_,y,d',_,D',_,_,Nt',_,_,_⟩ := last_tracking_exact_child out.2 Gr L.2.1 M Qc
  have S : maxplus c G=(out.1+1,d'.rows) := by
    rcases maximal_extension_difference c G T with same | ⟨e,p',z,Y,Ec,_,_,_⟩
    · have stop := (maxplus_spec c G).2
      rw [same,stopZero_agrees zero,nextRows_eq_ec,D'] at stop
      cases stop
    · have ex : e.rows=d'.rows := Option.some.inj (Ec.symm.trans D')
      exact Y.trans (congrArg (fun r => (out.1+1,r)) ex)
  have dsame : d.rows=d'.rows := congrArg Prod.snd (Z.symm.trans S)
  have Dd : ec out.2=some d.rows := dsame.symm ▸ D'
  obtain ⟨p',z,dep,J,_,Shape,_,Ddep,endp,_⟩ :=
    last_tracking_depth_exact out.2 d Gr L.2.1 zero Dd Nt
  obtain ⟨dc,dd,C,D,H,E⟩ := critical_run_value_380_7c c G T P
  have same : dd=dep := Option.some.inj (D.symm.trans Ddep)
  obtain ⟨m,_,uniq⟩ := first_rejection_unique out.2 d Gr zero L.2.1 Dd Nt
  have pq : p'=p := (uniq p' J).trans (uniq p Rej).symm
  rw [pq] at endp
  exact ⟨dc,dd,z,d,C,D,H,E,Z,Shape,Rej,Nt,same ▸ endp⟩

private theorem append_firstVal (c : IndexChain) (h : Next) :
    firstVal (append c.rows h)=firstVal c.rows := by
  have C := c.nonempty
  cases rows : c.rows with
  | nil => exact (C rows).elim
  | cons x xs =>
    cases h with
    | kappa k => simp [rows,append,firstVal,firstRow]
    | nu k =>
      cases xs with
      | nil =>
        have xn : x≠[] := c.nonemptyRow x (by simp [rows])
        cases x with
        | nil => exact (xn rfl).elim
        | cons a tail => simp [rows,append,firstVal,firstRow,headVal]
      | cons y ys =>
        cases ys <;> simp [rows,append,firstVal,firstRow,headVal]

theorem corrected_run_preserves_firstVal (c : IndexChain) (G : GuardedRegular c)
    {n : ℕ} {r : Grid} (E : correctedRun n c.rows=some r) :
    firstVal r=firstVal c.rows := by
  induction n generalizing c with
  | zero =>
    have h : c.rows=r := Option.some.inj E
    rw [←h]
  | succ n IH =>
    cases S : stopZero c.rows with
    | none => simp [correctedRun,S] at E
    | some d =>
      obtain ⟨t,T,J⟩ := corrected_step c G S
      have E' : correctedRun n t.rows=some r := by simpa [correctedRun,S,T] using E
      have nz : c.rows≠[[0]] := by intro Z; simp [Z,stopZero] at S
      have EC : ec c=some t.rows := by
        rw [stopZero_agrees nz,nextRows_eq_ec,←T] at S
        exact S
      cases K : indexOf c with
      | none => simp [ec,K] at EC
      | some h =>
        have V : t.rows=append c.rows h := by simpa [ec,K] using EC.symm
        exact (IH t J E').trans (V ▸ append_firstVal c h)

theorem critical_successor_first_cell_suffix (c : IndexChain) (G : GuardedRegular c)
    (T : Tracking c) (P : CriticalAt c.rows (0,0))
    (positive : 0 < fixedOps.kappa [] (tEnd (firstVal c.rows))) :
    ∃ v, value fixedOps (setLast (indexPrefix c.rows 0 1) (nth c.rows 1 2+1)) =
      v+fixedOps.kappa [] (tEnd (firstVal c.rows)) := by
  let out := maximalTracking c G T
  have spec := maximalTracking_spec c G T
  obtain ⟨dc,dd,y,d,_,_,V,E,_,_,_,_,term⟩ := critical_successor_factor c G T P
  have first := corrected_run_preserves_firstVal c G spec.1
  have eq : tailValue fixedOps out.2.rows 1 1=fixedOps.kappa [] (tEnd (firstVal c.rows)) := by
    change fixedOps.kappa [] (tEnd (nth out.2.rows 1 1))=_
    have n : nth out.2.rows 1 1=firstVal out.2.rows := by
      cases R : out.2.rows with
      | nil => rfl
      | cons r rs =>
        cases r <;> simp [R,nth,entryAt,firstVal,firstRow,headVal]
    rw [n,first]
  change tEnd dd=tailValue fixedOps out.2.rows 1 1 at term
  rw [eq] at term
  have D : dd≠0 := by
    intro Z
    have t0 : tEnd 0=0 := by
      have no : ¬∃ p q, IsLastSplit p q (0:O) := by
        rintro ⟨p,q,h⟩
        have le : q ≤ p+q := le_add_self
        rw [←h.1] at le
        exact h.2.2.1 (le_antisymm le zero_le)
      simp [tEnd,lastSplit,no]
    rw [Z,t0] at term
    exact positive.ne' term.symm
  obtain ⟨n,N⟩ := exists_eq_tEnd_mul D
  refine ⟨value fixedOps out.2.rows+(tEnd dd)*n,?_⟩
  change value fixedOps (setLast (indexPrefix c.rows 0 1) (nth c.rows 1 2+1))=_
  rw [←E,←V,←term]
  conv_lhs => rw [N,mul_add,mul_one,←add_assoc]

open DotWilkenBridgeEpsilonGridIdentity
open DotWilkenBridgeOneRowTracking (core_twoCells_tracking)
open Wilken2021W88SuccessorRootAssignment (twoCells)
open Wilken2021W169NuBaseFloor (operator_nu_base_floor)
open Wilken2021W87CheckedTrackingOperands (ValidNu)
open Wilken2021W79ReferenceExtension (Anchored)
open Wilken2021W194ChiOneCriticalExtension (submaximal_chi_one_critical_last)

private theorem singleton_scope_exists {a : O} (A : IsEps a) (ai : a < infOp 1) :
    ∃ S : Scope [a], S.stack.base=a ∧ S.stack.μ=muBase 1 a := by
  have ct := ai.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
  have RA : RefEnd (max (upsilon (0+(0:O))) 1) [a] a := by
    simpa [upsilon_zero] using (RefEnd.first (one_lt_of_eps A) A ai)
  have R : Anchored 0 [a] a := Anchored.inner 0 RA
  obtain ⟨S,B,_⟩ := Scope.ofAnchor (.inl rfl) R ct
  have N : S.stack.fullRefs≠[] := by rw [S.refs]; simp
  have M := stack_mu S.legal N
  rw [B,segmentMu_one_of (one_lt_of_eps A) ai] at M
  exact ⟨S,B,M⟩

theorem fixed_value_two_cells {a b : O} (A : IsEps a) (ai : a < infOp 1)
    (M : b ≤ muBase 1 a) : value fixedOps [[a,b]]=fixedOps.nu [a] b := by
  let r : Grid := [[a,b]]
  have ae : tEnd a=a := tEnd_of_principal (principal_of_eps A) (one_lt_of_eps A).pos.ne'
  have sg : (initialSegment r).1=0 := by
    change (upsilonSeg a).1=0
    rw [upsilonSeg_eq_zero_iff.2 (ai.trans_eq upsilon_one.symm)]
  have rr : ers r 1 2=[a] := by
    rw [ers_row_entry _ le_rfl le_rfl,rs_core_first _ sg]
    change [tEnd a]=[a]
    rw [ae]
  have K := DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ A) ai
  have zero_ers : ers r 1 1=[] := by simp [ers,ref]
  have H : indexValue fixedOps r 1 1=eval [a] := by
    simp [indexValue,evalArgument,zero_ers,r,nth,entryAt,K]
  have T : tailValue fixedOps r 1 1=eval [a] := by
    simp [tailValue,evalArgument,zero_ers,r,endpoint,nth,entryAt,K,ae]
  have B : indexValue fixedOps r 1 2=fixedOps.nu [a] b := by
    simp [indexValue,evalArgument,rr,r,nth,entryAt]
  obtain ⟨S,_,U⟩ := singleton_scope_exists A ai
  have Q := operator_nu_base_floor (show ValidNu [a] b from ⟨S,by simp,U.symm ▸ M⟩)
  change valueAt fixedOps r 1 2=_
  rw [valueAt,valueAt,valueAt,H,T,B,zero_add,Ordinal.add_sub_cancel_of_le Q]

theorem critical_successor_singleton_dvd {a g : O} (A : IsEps a)
    (H : a ≤ DotWilkenHeight.towerID 1) (gt : 0 < g) (M : g+1 ≤ muBase 1 a)
    (chi : chiExt (baseΩ a) g=1)
    (G : GuardedRegular (twoCells a g)) :
    a∣fixedOps.nu [a] (g+1) := by
  let c := twoCells a g
  have ai := eps_first_sector_bho_inf H
  have T := core_twoCells_tracking A ai gt ((lt_add_one g).le.trans M)
  have ae : tEnd a=a := tEnd_of_principal (principal_of_eps A) (one_lt_of_eps A).pos.ne'
  have B : tEnd g < segmentMu (tEnd a) := by
    rw [ae,segmentMu_one_of (one_lt_of_eps A) ai]
    exact (tEnd_le gt.ne').trans_lt ((lt_add_one _).trans_le M)
  obtain ⟨S,base,cap⟩ := singleton_scope_exists A ai
  have mi : muBase 1 a < oneInf (baseΩ a) := by
    have Q := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ A) (one_lt_of_eps A).le ai
    rw [baseΩ_one] at Q
    have D := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) A
      (one_lt_of_eps A) (by simpa only [baseΩ_one] using Q)
    rw [baseΩ_one] at D
    simpa only [muBase,baseΩ_one] using
      (lemma_3_7_bounds stdLadder (baseLadder (.inr A)) (baseΩ_zero a) Q D).2
  have gi := ((lt_add_one g).trans_le M).trans mi
  have χ : chiExt (baseΩ (tEnd a)) (tEnd g)=1 := by
    rw [ae,chiExt_of_ne ((tEnd_le gt.ne').trans_lt gi).ne,←chi_tEnd (baseLadder (.inr A)) gt.ne',
      ←chiExt_of_ne gi.ne]
    exact chi
  have critical : CriticalAt c.rows (0,0) :=
    submaximal_chi_one_critical_last c G [] [] a g rfl B χ
  have K := first_sector_epsilon_grid_identity A H
  have pos : 0 < fixedOps.kappa [] (tEnd (firstVal c.rows)) := by
    change 0 < fixedOps.kappa [] (tEnd a)
    rw [ae,K]
    exact (one_lt_of_eps A).pos
  obtain ⟨v,V⟩ := critical_successor_first_cell_suffix c G T critical pos
  have D : setLast (indexPrefix c.rows 0 1) (nth c.rows 1 2+1)=[[a,g+1]] := rfl
  rw [D,fixed_value_two_cells A ai M] at V
  change fixedOps.nu [a] (g+1)=v+fixedOps.kappa [] (tEnd a) at V
  rw [ae,K] at V
  have q : tEnd (v+a)=a := tEnd_add _ (one_lt_of_eps A).pos.ne' |>.trans ae
  have nz : v+a≠0 := ((one_lt_of_eps A).pos.trans_le le_add_self).ne'
  obtain ⟨n,E⟩ := exists_eq_tEnd_mul nz
  exact ⟨n+1,V.trans (E.trans (congrArg (·*(n+1)) q))⟩

open Wilken2021W37FullLocalNu (fullNu fullNu_zero fullNu_principal fullNu_lim dualAt)
open Wilken2021W169NuBaseFloor (operator_nu_base_floor)
open Wilken2021W186StrictNuLower (operator_nu_strict_base)

theorem guarded_epsilon_two_cells {a b : O} (A : IsEps a)
    (ai : a < infOp 1) (b0 : 0 < b) (M : b ≤ muBase 1 a) :
    GuardedRegular (twoCells a b) := by
  have T := core_twoCells_tracking A ai b0 M
  have K := (tracking_iff _).1 T |>.1
  have aend := tEnd_of_principal (principal_of_eps A) (one_lt_of_eps A).pos.ne'
  refine ⟨K,?_,?_⟩
  · intro i j i1 ic j1 jc
    have it : i=1 := by change i ≤ 1 at ic; omega
    subst i
    have jt : j=1 := by change j < 2 at jc; omega
    subst j
    change ¬IsLimitUpsilonRoot (tEnd a)
    rw [aend]
    rintro ⟨l,_,Ll⟩
    have L : l≠0 := by
      intro Z
      exact (one_lt_of_eps A).pos.ne' (by simpa [Z,upsilon_zero] using Ll)
    have h := upsilon_strictMono.monotone (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 L))
    exact ai.not_ge (by simpa [Ll,upsilon_one] using h)
  · intro r h x hx
    have aC := ai.trans (infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0))
    have N := (evalMuBounds (.inl rfl : IsE1 (1:O)) A (one_lt_of_eps A) ai).2
    have bC := M.trans_lt (N.trans (infOp_lt_omega1 (.inr A) aC))
    change r∈([[a,b]] : Grid) at h
    have R : r=[a,b] := by simpa using h
    rw [R] at hx
    rcases (by simpa using hx : x=a ∨ x=b) with rfl|rfl
    · exact aC
    · exact bC

private theorem dvd_add_principal_suffix {a p v : O} (A : IsAddPrincipal a)
    (P : IsAddPrincipal p) (L : a ≤ p) : a∣v+p := by
  have E := (tEnd_add v P.2).trans (tEnd_of_principal P.1 P.2)
  have N : v+p≠0 := (P.2.bot_lt.trans_le le_add_self).ne'
  obtain ⟨n,F⟩ := exists_eq_tEnd_mul N
  have D := principal_dvd_of_le A.1 A.2 P.1 P.2 L
  rw [F,E]
  exact D.trans (dvd_mul_right _ _)

theorem fixed_nu_singleton_dvd_through_bho {a b : O}
    (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) (M : b ≤ muBase 1 a) :
    a∣fixedOps.nu [a] b := by
  have ai := eps_first_sector_bho_inf H
  obtain ⟨S,base,cap⟩ := singleton_scope_exists A ai
  let κ := fun x => (trackingPair [a] x).1
  let dp := fun x => (trackingPair [a] x).2
  have F (x : O) (Q : x ≤ muBase 1 a) : fixedOps.nu [a] x=fullNu [a] a κ dp x := by
    change trackingNu [a] x=_
    let E : [a]≠[] ∧ Nonempty (Scope [a]) := ⟨by simp,⟨S⟩⟩
    rw [trackingNu,dif_pos E]
    dsimp only
    rw [scope_unique E.1 (Classical.choice E.2) S,cap,if_pos Q,base]
  have Ev : eval [a]=a :=
    (DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ A) ai).symm.trans
      (first_sector_epsilon_grid_identity A H)
  have P (d : O) (D : IsAddPrincipal d) (d1 : 1 < d) (dm : d ≤ muBase 1 a) :
      IsAddPrincipal (fixedOps.nu [a] d) ∧ a ≤ fixedOps.nu [a] d := by
    rw [fixed_nu_principal (by simp) S (cap.symm ▸ dm) D d1]
    refine ⟨Wilken2021W25Evaluator.evalO_isAddPrincipal _,?_⟩
    have strict := operator_nu_strict_base
      (show ValidNu [a] d from ⟨S,by simp,cap.symm ▸ dm⟩) D.2
    rw [fixed_nu_principal (by simp) S (cap.symm ▸ dm) D d1,Ev] at strict
    exact strict.le
  by_cases bz : b=0
  · subst b
    rw [F _ M,fullNu_zero]
    change a ∣ eval [a]
    rw [Ev]
  by_cases bs : ∃ g : O, b=g+1
  · obtain ⟨g,z⟩ := bs
    rw [z] at M ⊢
    have D : dualAt a g=0 ∨ dualAt a g=1 := by unfold dualAt; omega
    rcases D with d|d
    · have hc : chiExt (baseΩ a) g=1 := by
        have U : chiExt (baseΩ a) g ≤ 1 := by
          unfold chiExt
          split
          · decide
          · exact chi_le_one _
        unfold dualAt at d
        omega
      have g0 : 0 < g := by
        by_contra! no
        have Z := le_antisymm no (zero_le : (0:O) ≤ g)
        have za : (0:O) < a := (one_lt_of_eps A).pos
        have zI : (0:O) < oneInf (baseΩ a) := za.trans (lt_infOp (.inr A))
        have za' : (0:O) < baseΩ a 0 := by simpa only [baseΩ_zero] using za
        rw [Z,chiExt_of_ne zI.ne,chi_of_lt za'] at hc
        exact Nat.zero_ne_one hc
      exact critical_successor_singleton_dvd A H g0 M hc
        (guarded_epsilon_two_cells A ai g0 ((lt_add_one _).le.trans M))
    · obtain ⟨v,V⟩ := DotWilkenBridgeTerminalGridBound.singleton_nu_keeps_base_if_dual_one
        (show ValidNu [a] (g+1) from ⟨S,by simp,cap.symm ▸ M⟩) d
      rw [V,Ev]
      exact dvd_add_principal_suffix (epsP₁₉ A) (epsP₁₉ A) le_rfl
  · have bl : IsSuccLimit b := by
      rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
      refine ⟨bz,fun g hg => (Order.succ_le_of_lt hg).lt_of_ne ?_⟩
      intro E
      exact bs ⟨g,by simpa [Order.succ_eq_add_one] using E.symm⟩
    by_cases pr : IsAddPrincipal b
    · have b1 := Ordinal.omega0_le_of_isSuccLimit bl
      obtain ⟨Q,L⟩ := P b pr (one_lt_omega0.trans_le b1) M
      exact principal_dvd_of_le (principal_of_eps A) (one_lt_of_eps A).pos.ne' Q.1 Q.2 L
    · let g := (lastSplit b).1
      let d := (lastSplit b).2
      have N := lastSplit_spec (Ordinal.isSuccLimit_iff.1 bl).1
      change IsLastSplit g d b at N
      have g0 : g≠0 := by
        intro z
        have eq := N.1
        rw [z,zero_add] at eq
        exact pr (eq.symm ▸ ⟨N.2.1,N.2.2.1⟩)
      have d1 : 1 < d := by
        have h := Order.one_le_iff_ne_zero.2 N.2.2.1
        refine h.lt_of_ne ?_
        intro e
        have E := N.1
        rw [←e] at E
        exact (not_isSuccLimit_add_one g) (E ▸ bl)
      have dm : d ≤ muBase 1 a := (N.1.symm ▸ (le_add_self : d ≤ g+d)).trans M
      obtain ⟨Q,L⟩ := P d ⟨N.2.1,N.2.2.1⟩ d1 dm
      rw [F _ M,fullNu_lim _ _ _ _ bl N g0,←F _ dm]
      exact dvd_add_principal_suffix (epsP₁₉ A) Q L

#print axioms fixed_nu_singleton_dvd_through_bho
#print axioms fixed_value_two_cells
#print axioms critical_successor_singleton_dvd
#print axioms critical_successor_first_cell_suffix
#print axioms critical_successor_factor
end
end LogicUnity.CrossRepo.DotWilkenBridgeCriticalSuccessorFactor
