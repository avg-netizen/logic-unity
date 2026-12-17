import LogicUnity.CrossRepo.Wilken2021W190MaxMuNuConservation
namespace LogicUnity.CrossRepo.Wilken2021W191NuTerminalFactor
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval nuPrincipal)
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu fullNu_lim depthOffset)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain (Tracking)
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W186StrictNuLower
open LogicUnity.CrossRepo.Wilken2021W187ProperPrefixComparison
noncomputable section

private theorem nu_at_legal_scope {r : List O} (S : Scope r) (N : r≠[]) {x : O} (B : x ≤ S.stack.μ) :
    fixedOps.nu r x=fullNu r S.stack.base (fun y => (trackingPair r y).1) (fun y => (trackingPair r y).2) x := by
  change trackingNu r x=_
  let E : r≠[] ∧ Nonempty (Scope r) := ⟨N,⟨S⟩⟩
  rw [trackingNu,dif_pos E]
  dsimp only
  have Q : Classical.choice E.2=S := scope_unique N _ _
  rw [Q,if_pos B]

theorem nu_operand_terminal_decompose {r : List O} {x : O}
    (V : ValidNu r x) (nz : x≠0) (big : 1 < tEnd x) :
    IsAddPrincipal (fixedOps.nu r (tEnd x)) ∧
      ∃ b, fixedOps.nu r x=b+fixedOps.nu r (tEnd x) := by
  obtain ⟨S,N,B⟩ := V
  have xt : tEnd x ≤ S.stack.μ := (tEnd_le nz).trans B
  have Q := tEnd_spec nz
  refine ⟨?_,?_⟩
  · rw [fixed_nu_principal N S xt Q big]
    exact Wilken2021W25Evaluator.evalO_isAddPrincipal _
  · by_cases P : IsAddPrincipal x
    · rw [tEnd_of_principal P.1 P.2]
      exact ⟨0,(zero_add _).symm⟩
    · have ns : ¬∃ g : O, x=g+1 := by
        rintro ⟨g,E⟩
        rw [E,tEnd_add g one_ne_zero,tEnd_one] at big
        exact (lt_irrefl _) big
      have lim : IsSuccLimit x := by
        rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
        refine ⟨nz,fun g hg => (Order.succ_le_of_lt hg).lt_of_ne ?_⟩
        intro E
        exact ns ⟨g,by simpa [Order.succ_eq_add_one] using E.symm⟩
      let g := (lastSplit x).1
      have L : IsLastSplit g (tEnd x) x := lastSplit_spec nz
      have gn : g≠0 := by
        intro H
        apply P
        rw [L.1,H,zero_add]
        exact Q
      rw [nu_at_legal_scope S N B,fullNu_lim _ _ _ _ lim L gn,nu_at_legal_scope S N xt]
      exact ⟨_,rfl⟩

theorem principal_suffix_survives_left_subtraction {b x h : O}
    (P : IsAddPrincipal x) (H : h<x) :
    ∃ r, (b+x)-h=r+x := by
  by_cases hb : h≤b
  · refine ⟨b-h,?_⟩
    conv_lhs => arg 1; arg 1; rw [← Ordinal.add_sub_cancel_of_le hb]
    rw [add_assoc,Ordinal.add_sub_cancel]
  · have bx : b<x := (lt_of_not_ge hb).trans H
    refine ⟨0,?_⟩
    have q : x-h=x := (congrArg (fun y => y-h) (P.1.add_eq_right H).symm).trans (Ordinal.add_sub_cancel h x)
    rw [P.1.add_eq_right bx,zero_add,q]

theorem actual_nu_terminal_factor (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length)
    (B : 1 < endpoint c.rows i (j+1)) :
    tEnd (valueAt fixedOps c.rows i (j+1))=tailValue fixedOps c.rows i (j+1) := by
  let r := ers c.rows i (j+1)
  let x := nth c.rows i (j+1)
  let h := tailValue fixedOps c.rows i j
  let n := fixedOps.nu r (tEnd x)
  have x0 : x≠0 := (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il ih)) _
    (actual_operand_mem c il ih (j:=j+1) (by omega) (by omega))
  have V : ValidNu r x := valid_tail_nu G.1 G.2.1 (countable_operands c G) il ih jl jh le_rfl
  have Big : 1 < tEnd x := B
  obtain ⟨P,b,E⟩ := nu_operand_terminal_decompose V x0 Big
  have Vt : ValidNu r (tEnd x) := by
    obtain ⟨S,N,Q⟩ := V
    exact ⟨S,N,(tEnd_le x0).trans Q⟩
  have X : tEnd x≠0 := (tEnd_spec x0).2
  have ev : h=eval r := by
    change tailValue fixedOps c.rows i j=eval (ers c.rows i (j+1))
    rw [ers_row_entry _ il jl]
    exact nonfinal_tail_is_eval c G T nz il ih jl jh
  have hn : h<n := ev.trans_lt (operator_nu_strict_base Vt X)
  obtain ⟨q,F⟩ := principal_suffix_survives_left_subtraction (b:=b) P hn
  have dx : indexValue fixedOps c.rows i (j+1)=fixedOps.nu r x := by
    unfold indexValue evalArgument
    rw [if_neg (by omega : j+1≠1)]
  have dt : tailValue fixedOps c.rows i (j+1)=n := by
    unfold tailValue evalArgument
    rw [if_neg (by omega : j+1≠1)]
    rfl
  have vE : valueAt fixedOps c.rows i (j+1) =
      valueAt fixedOps c.rows i j+(indexValue fixedOps c.rows i (j+1)-h) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [valueAt]
  rw [vE,dx,E,F,dt,← add_assoc,tEnd_add _ P.2,tEnd_of_principal P.1 P.2]

#print axioms nu_operand_terminal_decompose
#print axioms principal_suffix_survives_left_subtraction
#print axioms actual_nu_terminal_factor
end
end LogicUnity.CrossRepo.Wilken2021W191NuTerminalFactor
