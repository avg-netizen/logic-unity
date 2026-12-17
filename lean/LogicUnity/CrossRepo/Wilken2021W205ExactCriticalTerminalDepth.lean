import LogicUnity.CrossRepo.Wilken2021W204CriticalRunValue
import LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
import LogicUnity.CrossRepo.Wilken2021W160MaximalExtensionDifference
namespace LogicUnity.CrossRepo.Wilken2021W205ExactCriticalTerminalDepth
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
private theorem same_append_cell {g : Grid} {u v : O} (h : g++[[u]]=g++[[v]]) : u=v := by
  have E := congrArg (fun G : Grid => G.getLast?) h
  simpa using E

private theorem next_frame_depth_exact (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {p : Pos} (P : CriticalAt c.rows p) (y : O) (yn : y≠0)
    (Y : tEnd y=endpoint c.rows (p.1+1) (p.2+1))
    (S : nextRows c.rows=some (c.rows++[[y]]))
    (f : Frame) (F : f.grid=c.rows)
    (H : CriticalFrame (p,endpoint c.rows (p.1+1) (p.2+1)) f) :
    ∃ d, fixedDepth c.rows=some d ∧ tEnd d=tailValue fixedOps c.rows (p.1+1) (p.2+1) ∧
      d=fixedOps.kappa (rs c.rows c.rows.length ((rowAt c.rows c.rows.length).length-1)) y := by
  let a := endpoint c.rows (p.1+1) (p.2+1)
  cases f with
  | singleton C q u s eu un B base below align =>
    change q++[[u]]=c.rows at F
    have step : nextRows (q++[[u]])=some ((q++[[u]])++[[y]]) := by rw [F]; exact S
    have up : s.stack.base < s.x := by
      rcases below.eq_or_lt with eq|lt
      · rw [choose_singleton,base,eu,(choose_none_iff _ _ _).2 (.inr (.inl ⟨rfl,eq⟩))] at step
        contradiction
      · exact lt
    have ne : ¬ IsEps s.x := by
      intro e
      have N := singleton_nu_general q u s base eu e up
      have E := Option.some.inj (step.symm.trans N)
      have L := congrArg List.length E
      simp at L
    have pr : IsAddPrincipal s.x := eu ▸ tEnd_spec un
    let w := log ω (s.x/s.stack.base)
    have K : nextRows (q++[[u]])=some ((q++[[u]])++[[w]]) := by
      rw [choose_singleton,base,eu]
      simp [choose,interior_not_root s up,up,up.ne,ne,append,w]
    have eq : y=w := same_append_cell (Option.some.inj (step.symm.trans K))
    have Q := current_quotient_guard
      (LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy.reference_policy s.stack.bases (s.stack.bases_E s.legal))
      (s.stack.baseE s.legal) (s.stack.countable_base s.legal) up s.inside pr ne
    let z := s.cut w Q.1
    have W : z.x=y := eq.symm
    have R := singleton_frame_mark_refs q u s eu un B base below align H
    rw [F] at R
    have ref : z.stack.fullRefs.filter (fun b => decide (b≤tEnd z.x)) = markRefs c.rows (p,a) := by
      change s.stack.fullRefs.filter (fun b => decide (b≤tEnd z.x)) = _
      rw [W,Y]
      exact R.symm
    have domA : Dominant a s.stack s.x := H.2
    have m : tEnd z.x∈z.stack.bases := by
      change tEnd z.x∈s.stack.bases
      rw [W,Y]
      exact domA.2.1
    have nref : s.stack.fullRefs≠[] := by
      obtain ⟨u',v',U,V,_⟩ := P.1.1
      obtain ⟨row,L,J⟩ := dom_iff_row.1 (show (p.1,p.2+1)∈dom c.rows from by
        change (entryAt _ _ _).isSome=true; rw [V]; rfl)
      have rowE : rowAt c.rows (p.1+1)=row := by simp [rowAt,L]
      have J' : p.2+1 ≤ (rowAt c.rows (p.1+1)).length := rowE.symm ▸ J.le
      intro E
      change s.stack.fullRefs.filter (fun b => decide (b≤tEnd z.x)) = rs c.rows (p.1+1) (p.2+1) at ref
      rw [E,List.filter_nil,rs_append (by omega) (by omega) J'] at ref
      simp at ref
    have tail := critical_kappa_at_mark c G T nz P z (by rwa [W]) (W.symm ▸ yn) m ref
    dsimp only at tail
    have scopeExact : rs c.rows c.rows.length ((rowAt c.rows c.rows.length).length-1)=z.stack.fullRefs := by
      rw [← F]
      change _=s.stack.fullRefs
      simpa [rowAt] using align.symm
    have kappaExact : (trackingPair z.stack.fullRefs z.x).1=
        fixedOps.kappa (rs c.rows c.rows.length ((rowAt c.rows c.rows.length).length-1)) y := by
      rw [scopeExact,← W]; rfl
    refine ⟨(trackingPair z.stack.fullRefs z.x).1,?_,tail.2,kappaExact⟩
    have dth : fixedDepth (q++[[u]])=some (trackingPair s.stack.fullRefs s.x).2 := by
      unfold fixedDepth chainDepth
      simp [rowAt,lastEnd,List.getLastD_eq_getLast?,eu,← align]
    have eqDepth : (trackingPair s.stack.fullRefs s.x).2 =
        (trackingPair z.stack.fullRefs z.x).1 := by
      rw [tracking_pair_from_state s nref,tracking_pair_from_state z nref]
      have L := fixed_log (fun x h => (globalFix x (h.trans C.small)).2) s pr up ne
      have L' : (localCountableFix s).2=(localCountableFix z).total := congrArg Prod.snd L
      rw [L']
      have Z := tail.1
      rw [tracking_pair_from_state z nref] at Z
      simp [Pair.total,Z]
    rw [← F,dth,eqDepth]
  | maximalMu C q pre u s eu e up B align =>
    change q++[pre++[u,s.enter.μ]]=c.rows at F
    have step : nextRows (q++[pre++[u,s.enter.μ]])=
        some ((q++[pre++[u,s.enter.μ]])++[[y]]) := by rw [F]; exact S
    have stop : ¬ continuedNu s.x s.enter.μ s.enter.cap := by
      intro go
      have N := continue_nu q pre u s eu e up go
      have E := Option.some.inj (step.symm.trans N)
      have L := congrArg List.length E
      simp at L
    have eq : y=s.enter.cap := same_append_cell (Option.some.inj (step.symm.trans (nu_kappa q pre u s eu e up stop)))
    let z := (epsilonCall s e up).dst
    have Sh : z.stack=s.enter := (epsilonCall_shape s e up).1
    have W : z.x=y := (epsilonCall_shape s e up).2.trans eq.symm
    have R := wide_frame_mark_refs q pre u s eu e up B align H
    rw [F] at R
    have ref : z.stack.fullRefs.filter (fun b => decide (b≤tEnd z.x)) = markRefs c.rows (p,a) := by
      rw [Sh,W,Y]
      exact R.symm
    have domA : Dominant a s.stack s.x := H.2
    have m : tEnd z.x∈z.stack.bases := by
      rw [Sh,W,Y]
      exact List.mem_cons_of_mem _ domA.2.1
    have tail := critical_kappa_at_mark c G T nz P z (by rwa [W]) (W.symm ▸ yn) m ref
    dsimp only at tail
    have scopeExact : rs c.rows c.rows.length ((rowAt c.rows c.rows.length).length-1)=z.stack.fullRefs := by
      rw [← F,Sh]
      simpa [rowAt,Nat.add_assoc] using align.symm
    have kappaExact : (trackingPair z.stack.fullRefs z.x).1=
        fixedOps.kappa (rs c.rows c.rows.length ((rowAt c.rows c.rows.length).length-1)) y := by
      rw [scopeExact,← W]; rfl
    refine ⟨(trackingPair z.stack.fullRefs z.x).1,?_,tail.2,kappaExact⟩
    let g := q++[pre++[u,s.enter.μ]]
    let i := q.length+1
    let j := pre.length+1
    have len : g.length=i := by simp [g,i]
    have ww : (rowAt g i).length=j+1 := by simp [g,i,j,rowAt,Nat.add_assoc]
    have wj : 1<j+1 := by simp [j]
    have base : (maxBase g i).value=s.x := by
      change (baseAt g i (rowAt g i).length).value=_
      rw [base_previous_column _ _ _ (ww.symm ▸ wj),ww,Nat.add_sub_cancel]
      simpa [g,i,j,endpoint,nth,entryAt,rowAt] using eu
    have U := (mu_principal_pos s e up).1
    have last : lastEnd g i=s.enter.μ := by
      simpa [g,i,lastEnd,rowAt,List.getLastD_eq_getLast?] using tEnd_of_principal U.1 U.2
    have notRoot := interior_not_root s up
    have md : ¬ IsLimitUpsilonRoot s.x := by
      rintro ⟨l,_,hl⟩
      exact notRoot ⟨l,hl.symm⟩
    have lm : globalLambda s.x=s.enter.cap :=
      (globalLambda_nonroot (by rintro ⟨k,h⟩; exact notRoot ⟨k,h.symm⟩)).trans (mu_data s e up).2.1
    rw [← F]
    change fixedDepth g=_
    unfold fixedDepth chainDepth
    rw [len]
    dsimp only
    rw [ww,if_neg (not_le.2 wj),base,guardedMu,if_pos ⟨e,md⟩]
    dsimp only
    rw [last,(mu_data s e up).1,if_neg (lt_irrefl _),if_pos rfl,Nat.add_sub_cancel,lm,← align,← Sh]
    rw [show z.stack.cap=z.x by rw [Sh,W,eq]]
    change some ((trackingPair z.stack.fullRefs z.x).1 + (trackingPair z.stack.fullRefs z.x).2)=_
    rw [tail.1,add_zero]

theorem last_tracking_depth_exact (c b : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (S : ec c=some b.rows) (N : ¬ Tracking b) :
    ∃ (p : Pos) (y d : O), Rejection b.rows p ∧ CriticalAt c.rows p ∧
      b.rows=c.rows++[[y]] ∧ tEnd y=endpoint c.rows (p.1+1) (p.2+1) ∧
      fixedDepth c.rows=some d ∧ tEnd d=tailValue fixedOps c.rows (p.1+1) (p.2+1) ∧
      d=fixedOps.kappa (rs c.rows c.rows.length ((rowAt c.rows c.rows.length).length-1)) y := by
  obtain ⟨p,Q,_⟩ := first_rejection_unique c b G nz T S N
  have P : CriticalAt c.rows p := by
    cases K : indexOf c with
    | none => simp [ec,K] at S
    | some h =>
      have E : b.rows=append c.rows h := by simpa [ec,K] using S.symm
      exact critical_backwards c h K b E Q.2.1
  have M : NoTrackingChild c := by
    intro d D td
    have B : b.rows=d.rows := Option.some.inj (S.symm.trans D)
    have E : b=d := by cases b; cases d; cases B; rfl
    exact N (E.symm ▸ td)
  obtain ⟨_,y,b',yn,S',F,_,_,_,Y,_⟩ := last_tracking_exact_child c G T M P
  have E : b.rows=b'.rows := Option.some.inj (S.symm.trans S')
  have K : nextRows c.rows=some (c.rows++[[y]]) := by rw [nextRows_eq_ec,S',F]
  rcases critical_chain_frame_or_start c G T P with ⟨f,fF,H⟩|⟨_,_,_,I,J⟩
  · obtain ⟨d,D,B,Kappa⟩ := next_frame_depth_exact c G T nz P y yn Y K f fF H
    exact ⟨p,y,d,Q,P,E.trans F,Y,D,B,Kappa⟩
  · obtain ⟨_,b'',_,B,TB,_⟩ := critical_last_entry c G nz T P I J
    exact (M b'' B TB).elim


theorem complete_380_7c (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    {p : Pos} (P : CriticalAt c.rows p) :
    let out := maximalTracking c G T
    let q := indexPrefix c.rows p.1 (p.2+1)
    ∃ (dc dd y : O) (d : IndexChain),
      fixedDepth c.rows=some dc ∧ fixedDepth out.2.rows=some dd ∧
      value fixedOps out.2.rows+dd=value fixedOps c.rows+dc ∧
      value fixedOps c.rows+dc=value fixedOps (setLast q (nth c.rows (p.1+1) (p.2+2)+1)) ∧
      maxplus c G=(out.1+1,d.rows) ∧ d.rows=out.2.rows++[[y]] ∧
      Rejection d.rows p ∧ ¬ Tracking d ∧
      dd=fixedOps.kappa (rs out.2.rows out.2.rows.length ((rowAt out.2.rows out.2.rows.length).length-1)) y := by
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
  obtain ⟨p',z,dep,J,_,Shape,_,Ddep,_,Dep⟩ :=
    last_tracking_depth_exact out.2 d Gr L.2.1 zero Dd Nt
  obtain ⟨dc,dd,C,D,H,E⟩ := critical_run_value_380_7c c G T P
  have same : dd=dep := Option.some.inj (D.symm.trans Ddep)
  exact ⟨dc,dd,z,d,C,D,H,E,Z,Shape,Rej,Nt,same.trans Dep⟩

#print axioms last_tracking_depth_exact
#print axioms complete_380_7c
end
end LogicUnity.CrossRepo.Wilken2021W205ExactCriticalTerminalDepth
