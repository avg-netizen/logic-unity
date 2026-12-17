import LogicUnity.CrossRepo.Wilken2021W201FullSubmaximalKappa
namespace LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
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
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W63TrackingDepth
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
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
open LogicUnity.CrossRepo.Wilken2021W99UniformFiniteKappaTail
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
open LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
open LogicUnity.CrossRepo.Wilken2021W192SubmaximalNuExactLoss
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness (scopedLength)
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification (stack_last_full)
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier (segmentMu_le_inf)
open LogicUnity.CrossRepo.Wilken2021W161PrefixEvaluation (valueAt_append_rows)
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W193ChiZeroSeparator
open LogicUnity.CrossRepo.Wilken2021W194ChiOneCriticalExtension
open LogicUnity.CrossRepo.Wilken2021W198KappaHandoffPair
open LogicUnity.CrossRepo.Wilken2021W200GeneralKappaSuccessor
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (CriticalAt)
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W173TerminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W181WideDepthPositive
open LogicUnity.CrossRepo.Wilken2021W182NonterminalSingletonDepth
open LogicUnity.CrossRepo.Wilken2021W199KappaConservation
open LogicUnity.CrossRepo.Wilken2021W201FullSubmaximalKappa
noncomputable section
def stepGap (g : Grid) : O :=
  let i := g.length
  let w := (rowAt g i).length
  let a := (maxBase g i).value
  let x := lastEnd g i
  if w≤1 then 0 else
    if x < segmentMu a then ((1-chiExt (baseΩ a) x : ℕ):O)*tailValue fixedOps g i (w-1) else 0

def CompleteEnd (g : Grid) : Prop :=
  (rowAt g g.length).length=1 ∨ lastEnd g g.length=segmentMu (maxBase g g.length).value

theorem step_gap_zero_of_complete {g : Grid} (H : CompleteEnd g) : stepGap g=0 := by
  unfold stepGap
  dsimp only
  rcases H with H|H
  · rw [H,if_pos le_rfl]
  · split
    · rfl
    · rw [H,if_neg (lt_irrefl _)]

theorem last_row_shapes (c : IndexChain) :
    (∃ (p : Grid) (u : O), c.rows=p++[[u]]) ∨
      ∃ (p : Grid) (pre : List O) (u v : O), c.rows=p++[pre++[u,v]] := by
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have R : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have ne := c.nonemptyRow _ (List.getLast_mem c.nonempty)
  let t := r.dropLast
  let v := r.getLast ne
  have E : r=t++[v] := (List.dropLast_append_getLast ne).symm
  by_cases empty : t=[]
  · exact .inl ⟨p,v,by simp [R,E,empty]⟩
  · let pre := t.dropLast
    let u := t.getLast empty
    have A : t=pre++[u] := (List.dropLast_append_getLast empty).symm
    exact .inr ⟨p,pre,u,v,by rw [R,E,A,List.append_assoc]; rfl⟩

theorem repaired_depth_defined (c : IndexChain) (G : GuardedRegular c) (T : Tracking c) :
    ∃ dp : O, fixedDepth c.rows=some dp := by
  by_cases W : 1 < (rowAt c.rows c.rows.length).length
  · obtain ⟨dp,D,_⟩ := wide_depth_positive c G T W
    exact ⟨dp,D⟩
  · have N : 0 < (rowAt c.rows c.rows.length).length :=
      List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem?
        (row_lookup (List.length_pos_iff.2 c.nonempty) le_rfl)))
    have w : (rowAt c.rows c.rows.length).length=1 := by omega
    by_cases S : stopZero c.rows=none
    · exact ⟨0,terminal_singleton_depth c G w S⟩
    · have nz : c.rows≠[[0]] := by
        intro E
        exact S (by simp [stopZero,E])
      have M : nextRows c.rows≠none := fun h => S ((stopZero_agrees nz).trans h)
      obtain ⟨⟨dp,D,_⟩,_⟩ := nonterminal_singleton_depth_and_extension c G T nz w M
      exact ⟨dp,D⟩

theorem maximal_tracking_step_balance (c d : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) (Td : Tracking d) (D : ec c=some d.rows) :
    ∃ dc dd : O, fixedDepth c.rows=some dc ∧ fixedDepth d.rows=some dd ∧
      value fixedOps d.rows+dd+stepGap c.rows=value fixedOps c.rows+dc := by
  rcases last_row_shapes c with ⟨p,u,E⟩|⟨p,pre,u,v,E⟩
  · obtain ⟨dc,dd,C,F,H⟩ := full_380_4c c d G T nz Td D (.inl ⟨p,u,E⟩)
    have W : (rowAt c.rows c.rows.length).length=1 := by simp [E,rowAt]
    exact ⟨dc,dd,C,F,by simpa [step_gap_zero_of_complete (.inl W)] using H⟩
  · let i := p.length+1
    let j := pre.length+1
    let a := tEnd u
    let x := tEnd v
    have len : c.rows.length=i := by simp [E,i]
    have W : (rowAt c.rows i).length=j+1 := by simp [E,i,j,rowAt,Nat.add_assoc]
    have il : 1 ≤ i := by simp [i]
    have jl : 1 ≤ j := by simp [j]
    have jh : j < (rowAt c.rows i).length := by rw [W]; omega
    have P : endpoint c.rows i j=a := by simp [E,i,j,a,endpoint,nth,entryAt]
    have Q : lastEnd c.rows i=x := by simp [E,i,x,lastEnd,rowAt]
    have B : (maxBase c.rows i).value=a := by
      change (baseAt c.rows i (rowAt c.rows i).length).value=_
      rw [base_previous_column _ _ _ (W.symm ▸ (by omega : 1 < j+1)),W,Nat.add_sub_cancel,P]
    by_cases Sub : x < segmentMu a
    · have gap : stepGap c.rows =
          ((1-chiExt (baseΩ a) x : ℕ):O)*tailValue fixedOps c.rows i j := by
        unfold stepGap
        rw [len]
        dsimp only
        rw [W,if_neg (by omega : ¬j+1≤1),B,Q,if_pos Sub,Nat.add_sub_cancel]
      cases N : indexOf c with
      | none => simp [ec,N] at D
      | some step =>
        cases step with
        | kappa y =>
          obtain ⟨dc,dd,A,F,H,_⟩ := submaximal_kappa_exact c d G T nz Td p pre u v y E Sub N D
          exact ⟨dc,dd,A,F,by rw [gap]; exact H⟩
        | nu y =>
          obtain ⟨dc,dd,A,F,_,_,H⟩ := submaximal_nu_exact_loss c d G T nz p pre u v y E Sub N D
          exact ⟨dc,dd,A,F,by rw [gap]; exact H⟩
    · have M := (edge_current G.1.1 il len.ge jl jh).2
      have vEq : nth c.rows i (j+1)=v := by simp [E,i,j,nth,entryAt]
      rw [P,vEq] at M
      have V : v≠0 := by
        have H := actual_operand_mem c il len.ge (j:=j+1) (by omega) (by rw [W])
        rw [vEq] at H
        exact (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il len.ge)) _ H
      have MX : x=segmentMu a := ((tEnd_le V).trans M).antisymm (le_of_not_gt Sub)
      obtain ⟨dc,dd,A,F,H⟩ := full_380_4c c d G T nz Td D (.inr ⟨p,pre,u,v,E,MX⟩)
      have C : CompleteEnd c.rows := .inr (by rw [len,Q,B,MX])
      exact ⟨dc,dd,A,F,by simpa [step_gap_zero_of_complete C] using H⟩

theorem maximal_child_complete_end (c d : IndexChain) (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) (D : ec c=some d.rows) : CompleteEnd d.rows := by
  cases N : indexOf c with
  | none => simp [ec,N] at D
  | some step =>
    cases step with
    | kappa y =>
      have F : d.rows=c.rows++[[y]] := Option.some.inj (D.symm.trans (by rw [ec,N]; rfl))
      exact .inl (by simp [F,rowAt])
    | nu y =>
      let p := c.rows.dropLast
      let r := c.rows.getLast c.nonempty
      have R : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
      let i := p.length+1
      let j := r.length
      have len : c.rows.length=i := by simp [R,i]
      have rn := c.nonemptyRow _ (List.getLast_mem c.nonempty)
      have jl : 1 ≤ j := List.length_pos_iff.2 rn
      have il : 1 ≤ i := by simp [i]
      have Q : rowAt c.rows i=r := by simp [R,i,rowAt]
      have Pick : choose j (maxBase c.rows i).value (lastEnd c.rows i)=some (.nu y) := by
        change choose (rowAt c.rows c.rows.length).length (maxBase c.rows c.rows.length).value (lastEnd c.rows c.rows.length)=_ at N
        rwa [len,Q] at N
      obtain ⟨_,E,_,Y⟩ := choose_nu_data Pick
      have F : d.rows=p++[r++[y]] := by
        have Z : ec c=some (p++[r++[y]]) := by rw [ec,N]; simp [R,append_nu_form]
        exact Option.some.inj (D.symm.trans Z)
      have dl : d.rows.length=i := by simp [F,i]
      have w : (rowAt d.rows i).length=j+1 := by simp [F,i,j,rowAt]
      have P : endpoint d.rows i j=lastEnd c.rows i := by
        change tEnd ((entryAt d.rows (i-1) (j-1)).getD 0)=_
        rw [lastEnd,Q,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?]
        have h : r.length-1 < r.length := by change r.length-1 < j; dsimp [j] at jl ⊢; omega
        simp [F,i,j,entryAt,List.getElem_append_left h,List.getElem?_eq_getElem h]
      have B : (maxBase d.rows i).value=lastEnd c.rows i := by
        change (baseAt d.rows i (rowAt d.rows i).length).value=_
        rw [base_previous_column _ _ _ (w.symm ▸ (by omega : 1 < j+1)),w,Nat.add_sub_cancel,P]
      have Gd := guarded_step_closure c d G nz D
      have md := Gd.2.1 i j il dl.ge jl (w.symm ▸ Nat.lt_succ_self j)
      rw [P] at md
      have U : IsAddPrincipal y := Y.symm ▸ segment_mu_principal E md
      have de : lastEnd d.rows i=y := by simpa [F,i,lastEnd,rowAt,List.getLastD_eq_getLast?] using tEnd_of_principal U.1 U.2
      exact .inr (by rw [dl,de,B,Y])

theorem maximal_child_gap_zero (c d : IndexChain) (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) (D : ec c=some d.rows) : stepGap d.rows=0 :=
  step_gap_zero_of_complete (maximal_child_complete_end c d G nz D)

#print axioms repaired_depth_defined
#print axioms maximal_tracking_step_balance
#print axioms maximal_child_complete_end
#print axioms maximal_child_gap_zero
end
end LogicUnity.CrossRepo.Wilken2021W202MaximalStepBalance
