import LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
namespace LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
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
noncomputable section

private theorem principal_products (r : List O) (P : ∀ a∈r, IsAddPrincipal a) : IsAddPrincipal r.prod := by
  induction r with
  | nil => exact ⟨isPrincipal_add_one,one_ne_zero⟩
  | cons a r ih =>
    exact eval_mul_principal (P a (by simp)) (ih fun b h => P b (List.mem_cons_of_mem _ h))

theorem eval_cut_principal (q : List O) (x : O) : IsAddPrincipal (evalCut q x) := by
  unfold evalCut
  split
  · apply eval_mul_principal (Wilken2021W25Evaluator.evalO_isAddPrincipal q)
    unfold mnfTail
    exact principal_products _ (fun b h => (mnf_normal x).2 _ (List.mem_of_mem_tail h) |>.2)
  · exact Wilken2021W25Evaluator.evalO_isAddPrincipal _

theorem local_principal_kappa {C : Block} (s : State C) (P : IsAddPrincipal s.x) :
    IsAddPrincipal (localCountableFix s).1 := by
  rw [repaired_principal_cut s P]
  exact eval_cut_principal _ _

theorem local_kappa_terminal {C : Block} (s : State C) (N : s.x≠0) :
    tEnd (localCountableFix s).1=(localCountableFix (s.cut (tEnd s.x) (tEnd_le N))).1 := by
  induction s using wfCalls.induction with
  | h s ih =>
    by_cases P : IsAddPrincipal s.x
    · have e := tEnd_of_principal P.1 P.2
      have Q : s.cut (tEnd s.x) (tEnd_le N)=s := by cases s; simp [State.cut] at *; congr
      rw [Q]
      exact tEnd_of_principal (local_principal_kappa s P).1 (local_principal_kappa s P).2
    · let K := chosenCut s N P
      let D := s.cut K.d K.dle
      let G := s.cut K.g K.gle
      have ed : tEnd D.x=tEnd s.x := (tEnd_add K.g K.dpos.ne').symm.trans (congrArg tEnd K.sum_eq)
      have Q : D.cut (tEnd D.x) (tEnd_le K.dpos.ne')=s.cut (tEnd s.x) (tEnd_le N) := by
        simp only [D,State.cut] at *
        congr
      have sm : Smaller D s := Prod.Lex.left _ _ K.d_smaller
      have hd := ih D sm K.dpos.ne'
      have U := fixed_sum (fun y h => (globalFix y (h.trans C.small)).2) s N P
      change localCountableFix s=((localCountableFix G).total+(localCountableFix D).1,(localCountableFix D).2) at U
      have Eq : tEnd (localCountableFix s).1=tEnd (localCountableFix D).1 := by
        rw [U]
        exact tEnd_add _ (local_kappa_positive D K.dpos.ne').ne'
      rw [Eq,hd,Q]

/-- In a virtual unit stack, principal κ is global even when the argument
is the lower terminal factor of an additive operand from a higher segment. -/
theorem virtual_kappa_principal_global {C : Block} (s : State C) (U : s.stack=.unit) (P : IsAddPrincipal s.x) :
    (localCountableFix s).1=paperGlobalPrincipal s.x := by
  by_cases h : C.floor < s.x
  · have inside : s.x < upsilon (C.limit+(C.width:O)+1) :=
      s.inside.trans_eq ((s.stack.shared_inf s.legal).trans (upsilon_add_one _).symm)
    have lo : upsilon (C.limit+(C.width:O)) < s.x := (le_max_left _ _).trans_lt h
    have Sig : upsilonSeg s.x=(C.limit,C.width) := upsilonSeg_unique C.valid lo.le inside
    have R : globalCut s.x=segPrefix C.limit C.width := by
      unfold globalCut
      rw [Sig]
      change (match C.width with | 0 => [] | n+1 => _) = _
      cases W : C.width with
      | zero => rfl
      | succ n =>
        have ne : s.x≠upsilon (C.limit+((n+1:ℕ):O)) := by rw [← W]; exact lo.ne'
        change (if s.x=upsilon (C.limit+((n+1:ℕ):O)) then segPrefix C.limit n else segPrefix C.limit (n+1)) = _
        rw [if_neg ne]
    have E : s.stack.fullRefs.filter (fun z => decide (z<s.x))=segPrefix C.limit C.width := by
      rw [U]
      change (segPrefix C.limit C.width++[]).filter _=_
      rw [List.append_nil]
      exact List.filter_eq_self.2 (fun a H => decide_eq_true ((segprefix_root _ _ _ H).2.trans_lt lo))
    rw [repaired_principal_cut s P,global_formula P,activeCut,if_pos h,R,E]
  · exact principal_outside_scope s P (le_of_not_gt h)

theorem public_kappa_terminal {r : List O} {x : O} (H : ValidKappa r x) (N : x≠0) :
    tEnd (fixedOps.kappa r x)=fixedOps.kappa r (tEnd x) := by
  rcases H with ⟨rfl,ct⟩ | ⟨S,n,⟨cap,inside⟩ | ⟨closed,U⟩⟩
  · let s := rootState x ct
    have A : fixedOps.kappa [] x=(localCountableFix s).1 := by
      change (trackingPair [] x).1=_
      rw [trackingPair,if_pos rfl,dif_pos ct,globalFix_unfold ct N]
    rw [A,local_kappa_terminal s N]
    exact (virtual_kappa_principal_global (s.cut (tEnd x) (tEnd_le N)) rfl (tEnd_spec N)).trans
      (fixed_kappa_global _ ((tEnd_le N).trans_lt ct) (tEnd_spec N)).symm
  · let s : State S.block := ⟨S.stack,x,S.legal,cap,inside⟩
    have A : s.stack.fullRefs=r := S.refs
    have E := congrArg Prod.fst (tracking_pair_from_state s (A.symm ▸ n))
    have E' := congrArg Prod.fst (tracking_pair_from_state (s.cut (tEnd x) (tEnd_le N)) (A.symm ▸ n))
    change fixedOps.kappa s.stack.fullRefs x=(localCountableFix s).1 at E
    change fixedOps.kappa s.stack.fullRefs (tEnd x)=(localCountableFix (s.cut (tEnd x) (tEnd_le N))).1 at E'
    rw [A] at E E'
    rw [E,local_kappa_terminal s N,← E']
  · have P := epsP₁₉ (closed.symm ▸ opow_infOp (S.stack.baseE S.legal))
    rw [tEnd_of_principal P.1 P.2]
    have A : fixedOps.kappa r x=x := by
      change (trackingPair r x).1=x
      let E : Nonempty (Scope r) := ⟨S⟩
      have Q : Classical.choice E=S := scope_unique n _ _
      rw [trackingPair,if_neg n,dif_pos E,Q,scopeFix,dif_neg (fun h => h.2.ne closed),if_pos ⟨closed,U⟩]
    rw [A,tEnd_of_principal P.1 P.2]

theorem actual_head_value_terminal (c : IndexChain) (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {i : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length) :
    tEnd (valueAt fixedOps c.rows i 1)=tailValue fixedOps c.rows i 1 := by
  have R := List.mem_of_getElem? (row_lookup il ih)
  have j := List.length_pos_iff.2 (c.nonemptyRow _ R)
  have n := (good_regular c G.1 nz).pos _ R _ (actual_operand_mem c il ih le_rfl j)
  have V := valid_head G.1 G.2.1 (countable_operands c G) il ih le_rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [valueAt]
  change tEnd (_ + fixedOps.kappa (ers c.rows k.succ 1) (nth c.rows k.succ 1)) =
    fixedOps.kappa (ers c.rows k.succ 1) (tEnd (nth c.rows k.succ 1))
  have NN : fixedOps.kappa (ers c.rows k.succ 1) (nth c.rows k.succ 1) ≠ 0 := (tracking_kappa_positive V n).ne'
  rw [tEnd_add _ NN,public_kappa_terminal V n]

#print axioms local_kappa_terminal
#print axioms public_kappa_terminal
#print axioms actual_head_value_terminal
end
end LogicUnity.CrossRepo.Wilken2021W188KappaTerminalFactor
