import LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
import LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment
import LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail

namespace LogicUnity.CrossRepo.Wilken2021W171TerminalWideDepthAudit
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval kappa_closed_upper kappa_fixes_upsilon)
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
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W88SuccessorRootAssignment
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu fullNu_zero fullNu_successor depthOffset dualAt queried)
noncomputable section

abbrev a : O := upsilon 1
private theorem aE : IsEps a := by change ω ^ upsilon 1=upsilon 1; simpa using upsilon_succ_eps 0
private theorem a1 : 1<a := one_lt_of_eps aE
private theorem ac : a<ω₁ := by rw [show a=infOp 1 from upsilon_one]; exact infOp_lt_omega1 (.inl rfl) (stdΩ_one ▸ stdLadder.one_lt 0)
private theorem aend : tEnd a=a := tEnd_of_principal (epsP₁₉ aE).1 (epsP₁₉ aE).2
private theorem md : ¬ IsLimitUpsilonRoot a := by
  intro H
  obtain ⟨i,L,E⟩ := H
  have e : (1:O)=i := upsilon_strictMono.injective E
  rw [← e] at L
  have h := L.succ_lt (show (0:O)<1 from zero_lt_one)
  simp at h

def sample : IndexChain := twoCells a 1

theorem sample_tracking : Tracking sample := by
  have H := two_cell_tracking (l := 0) (.inl rfl) (b := 1) ⟨isPrincipal_add_one,one_ne_zero⟩
    (by change (1:O)≤upsilon (0+1); simpa only [zero_add] using a1.le)
  change Tracking (twoCells (upsilon (0+1)) 1) at H
  change Tracking (twoCells (upsilon 1) 1)
  simpa only [zero_add] using H

private theorem mu : segmentMu a=upsilon (1+1) := by
  simpa using (segmentMu_endpoint 0)
private theorem bound : 1 < segmentMu a := by
  rw [mu]
  exact a1.trans (upsilon_strictMono (lt_add_one _))

theorem sample_guarded : GuardedRegular sample := by
  refine ⟨(tracking_iff _).1 sample_tracking |>.1,?_,?_⟩
  · intro i j il ih jl jh
    have I : i=1 := by change i≤1 at ih; omega
    subst i
    have J : j=1 := by change j<2 at jh; omega
    subst j
    change ¬ IsLimitUpsilonRoot (tEnd a)
    rw [aend]
    exact md
  · intro r rm b bm
    have R : r=[a,1] := by simpa [sample,twoCells] using rm
    subst r
    simp at bm
    rcases bm with rfl|rfl
    · exact ac
    · exact a1.trans ac

theorem sample_stops : ec sample=none := by
  change (choose 2 (tEnd a) (tEnd 1)).map _=none
  rw [aend,tEnd_one,(choose_none_iff _ _ _).2 (.inr (.inr ⟨by decide,rfl⟩))]
  rfl

private theorem chi_one : chiExt (baseΩ a) 1=0 := by
  rw [chiExt_of_ne (a1.trans (lt_infOp (.inr aE))).ne]
  exact chi_of_lt (by simpa [baseΩ_zero] using a1)

theorem sample_no_critical (p : Pos) : ¬ CriticalAt sample.rows p := by
  rintro ⟨⟨⟨u,v,U,V,_⟩,_⟩,F,_⟩
  have I : p.1=0 := by
    have e : p.1<sample.rows.length := by
      have H : (p.1,p.2)∈dom sample.rows := by change (entryAt _ _ _).isSome=true; rw [U]; rfl
      obtain ⟨_,R,_⟩ := Wilken2021W142FirstTrackingRejection.dom_iff_row.1 H
      exact (List.getElem?_eq_some_iff.1 R).choose
    change p.1<1 at e
    omega
  have J : p.2=0 := by
    unfold entryAt at V
    rw [I] at V
    change ([a,1] : List O)[p.2+1]?=some v at V
    have e := (List.getElem?_eq_some_iff.1 V).choose
    simp at e
    omega
  change chiExt (baseΩ (tEnd ((entryAt sample.rows (p.1+1-1) (p.2+1-1)).getD 0)))
    (tEnd ((entryAt sample.rows (p.1+1-1) (p.2+2-1)).getD 0))=1 at F
  rw [I,J] at F
  change chiExt (baseΩ (tEnd a)) (tEnd 1)=1 at F
  rw [aend,tEnd_one,chi_one] at F
  exact zero_ne_one F

private theorem eval_a : eval [a]=a := by
  have h := kappa_closed_upper (l := 0) (.inl rfl) 0
  rw [kappa_fixes_upsilon] at h
  simpa [a,segPrefix] using h

private theorem scopeA : ∃ S : Scope [a], S.stack.base=a := by
  let C : Block := ⟨0,1,.inl rfl,by
    change max (upsilon (0+↑(1:ℕ))) 1<ω₁
    simp only [Nat.cast_one,zero_add,max_eq_left a1.le]
    exact ac⟩
  refine ⟨⟨C,.unit,trivial,?_⟩,?_⟩
  · simp [Stack.fullRefs,Stack.refs,C,segPrefix,a]
  · change max (upsilon (0+↑(1:ℕ))) 1=a
    simp [a,max_eq_left a1.le]

private theorem pair_zero : trackingPair [a] 0=(0,0) := by
  obtain ⟨S,B⟩ := scopeA
  let N : Nonempty (Scope [a]) := ⟨S⟩
  have ne : ([a] : List O)≠[] := by simp
  rw [trackingPair,if_neg ne,dif_pos N,scope_unique ne (Classical.choice N) S,scopeFix,
    dif_pos ⟨zero_le,zero_lt_one.trans (B.symm ▸ a1 |>.trans (lt_infOp (S.stack.baseE S.legal)))⟩]
  rw [localCountableFix,localFix_unfold,repairedBody,body]
  simp [first,selectPlan,S.refs]

private theorem rho_one : rhoExt (baseΩ a) 1=0 := by
  have I : (1:O) < infOp a := a1.trans (lt_infOp (.inr aE))
  rw [rhoExt_of_ne I.ne,rhoOp]
  have log : logend (1:O)=0 := by rw [logend,if_neg one_ne_zero]; change log ω (tEnd 1)=0; rw [tEnd_one,log_one_right]
  have lp : limPart 0=0 := by unfold limPart; simp
  simp [log,lp]

private theorem support : rs sample.rows 1 1=[a] := by
  have S : (initialSegment sample.rows).1=0 := by
    change (upsilonSeg a).1=0
    rw [upsilonSeg_unique (m := 1) (Or.inl (rfl : (0:O)=0)) (by simp [a])
      (by simpa [a] using upsilon_strictMono (lt_add_one (1:O)))]
  rw [rs_core_first _ S]
  change [tEnd a]=[a]
  rw [aend]

theorem sample_depth : fixedDepth sample.rows=some a := by
  unfold fixedDepth chainDepth
  change (if (2:ℕ)≤1 then _ else _) = _
  rw [if_neg (by decide)]
  change (match guardedMu (tEnd a) with | none => _ | some m => _) = _
  rw [aend,guardedMu,if_pos ⟨aE,md⟩]
  dsimp only
  change (if tEnd (1:O)<segmentMu a then _ else _) = _
  rw [tEnd_one,if_pos bound]
  change some (nuDepth (tEnd a) (tEnd 1) (tailValue fixedOps sample.rows 1 1) (fixedOps.kappa (rs sample.rows 1 1))
    (fun t => (trackingPair (rs sample.rows 1 1) t).2))=some a
  have T := nonfinal_tail_is_eval sample sample_guarded sample_tracking (by simp [sample,twoCells])
    (i := 1) (j := 1) le_rfl (by simp [sample,twoCells]) le_rfl (by decide)
  rw [aend,tEnd_one,T,support,eval_a,nuDepth,rho_one,chi_one]
  change some ((trackingPair [a] 0).1 + (trackingPair [a] 0).2 + (1-0 : ℕ)*a)=_
  simp [pair_zero]

theorem sample_maximal : (maximalTracking sample sample_guarded sample_tracking).2.rows=sample.rows := by
  let L := maximalTracking_spec sample sample_guarded sample_tracking
  have S : stopZero sample.rows=none := by
    rw [stopZero_agrees (by simp [sample,twoCells]),nextRows_eq_ec,sample_stops]
  cases h : (maximalTracking sample sample_guarded sample_tracking).1 with
  | zero =>
    have R := L.1
    rw [h,correctedRun] at R
    exact (Option.some.inj R).symm
  | succ n =>
    have R := L.1
    rw [h,correctedRun,S] at R
    cases R

private theorem nu_one : fixedOps.nu [a] 1=a+a := by
  obtain ⟨S,B⟩ := scopeA
  have ne : ([a] : List O)≠[] := by simp
  have E : [a]≠([] : List O) ∧ Nonempty (Scope [a]) := ⟨ne,⟨S⟩⟩
  have M : (1:O) ≤ S.stack.μ := by rw [stack_mu S.legal (S.refs.symm ▸ ne),B]; exact bound.le
  change trackingNu [a] 1=_
  rw [trackingNu,dif_pos E]
  dsimp only
  have sE : Classical.choice E.2=S := scope_unique ne _ _
  rw [sE,if_pos M,B]
  have I : (0:O) < infOp a := (a1.trans (lt_infOp (.inr aE))).bot_lt
  have c0 : chiExt (baseΩ a) 0=0 := by
    rw [chiExt_of_ne I.ne]
    exact chi_of_lt (by simpa [baseΩ_zero] using (a1.bot_lt : (0:O)<a))
  have r0 : rhoExt (baseΩ a) 0=0 := by
    rw [rhoExt_of_ne I.ne,rhoOp,logend,if_pos rfl]
    simp [limPart]
  rw [← zero_add (1:O),fullNu_successor,fullNu_zero,depthOffset,queried,dualAt,r0,c0]
  change eval [a] + ((trackingPair [a] 0).1+(trackingPair [a] 0).2) + ((↑(1-0 : ℕ) : O)*eval [a])=_
  simp [pair_zero,eval_a]

theorem sample_value : value fixedOps sample.rows=a+a := by
  have E := value_last_nu_replacement fixedOps [] [a] 1 (by simp)
  change value fixedOps sample.rows =
    value fixedOps [[a]] + (fixedOps.nu (rs sample.rows 1 1) 1 - tailValue fixedOps sample.rows 1 1) at E
  have T := nonfinal_tail_is_eval sample sample_guarded sample_tracking (by simp [sample,twoCells])
    (i := 1) (j := 1) le_rfl (by simp [sample,twoCells]) le_rfl (by decide)
  rw [T,support,eval_a,nu_one] at E
  have k : fixedOps.kappa [] a=a := (fixed_kappa_global a ac (epsP₁₉ aE)).trans (if_pos ⟨1,rfl⟩)
  have V : value fixedOps [[a]]=a := by
    unfold value
    change valueAt fixedOps [[a]] 1 1=a
    simp [valueAt,indexValue,evalArgument,ers,ref,nth,entryAt,k]
  rw [E,V,Ordinal.add_sub_cancel_of_le le_self_add]

theorem sample_value_not_root : value fixedOps sample.rows ∉ range upsilon := by
  rw [sample_value]
  rintro ⟨i,e⟩
  have L : a<a+a := lt_add_of_pos_right _ a1.bot_lt
  have I : a < infOp a := lt_infOp (.inr aE)
  have U : a+a < infOp a := principal_of_eps (opow_infOp (.inr aE)) I I
  have R := upsilon_add_one (1:O)
  rw [max_eq_left a1.le] at R
  have h : (1:O) < i := upsilon_strictMono.lt_iff_lt.1 (L.trans_eq e.symm)
  have b : 1+1 ≤ i := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h
  exact (U.trans_eq R.symm).not_ge ((upsilon_strictMono.monotone b).trans_eq e)

theorem sample_maxplus : (maxplus sample sample_guarded).2=sample.rows := by
  have H : IsTerminal sample.rows (0,sample.rows) := ⟨rfl,by
    rw [stopZero_agrees (by simp [sample,twoCells]),nextRows_eq_ec,sample_stops]⟩
  exact congrArg Prod.snd (terminal_unique (maxplus_spec sample sample_guarded) H)

theorem printed_380_7b_counterexample :
    Tracking sample ∧ (∀ p, ¬ CriticalAt sample.rows p) ∧
    value fixedOps sample.rows ∉ range upsilon ∧
    (maximalTracking sample sample_guarded sample_tracking).2.rows=sample.rows ∧
    fixedDepth (maximalTracking sample sample_guarded sample_tracking).2.rows=some a ∧ 0<a := by
  refine ⟨sample_tracking,sample_no_critical,sample_value_not_root,sample_maximal,?_,a1.bot_lt⟩
  rw [sample_maximal,sample_depth]

section Numeric
open R1Calculator
private def indexOne : NONote := ⟨.oadd .zero 1 .zero,by decide⟩
private def indexTwo : NONote := ⟨.oadd .zero 2 .zero,by decide⟩
theorem numeric_one_endpoint : endpoint indexOne.val=indexOne.val := by decide
theorem numeric_one_two_gap : intervalCheck indexOne indexTwo=false := by decide
end Numeric

#print axioms sample_guarded
#print axioms sample_no_critical
#print axioms sample_depth
#print axioms sample_maximal
#print axioms printed_380_7b_counterexample
#print axioms numeric_one_endpoint
#print axioms numeric_one_two_gap
end
end LogicUnity.CrossRepo.Wilken2021W171TerminalWideDepthAudit
