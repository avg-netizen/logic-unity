import LogicUnity.CrossRepo.Wilken2021W168AssociatedAddressUniqueness
namespace LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W157CriticalPrefixReach
open LogicUnity.CrossRepo.Wilken2021W163KappaUnitFallback
open LogicUnity.CrossRepo.Wilken2021W164HeadHistoryProjection
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W163KappaUnitFallback
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
  (eval kappaPrincipal kappa_fixes_upsilon kappa_closed_upper kappa_equals_segment_eval
    principal_segment_ts nuPrincipal nu_domain nu_assignment)
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W37FullLocalNu (fullNu)
noncomputable section

private abbrev repaired := LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336

theorem scope_reference_ts {r : List O} (S : Scope r) (ne : r≠[]) : IsExtTS r := by
  obtain ⟨C,s,L,R⟩ := S
  change s.fullRefs=r at R
  rw [← R] at ne ⊢
  cases s with
  | unit =>
    cases e : C.width with
    | zero => simp [Stack.fullRefs,Stack.refs,e,segPrefix] at ne
    | succ n =>
      have lo := upsilon_strictMono (lt_add_one (C.limit+(n:O)))
      have pe := epsP₁₉ (upsilon_succ_eps (C.limit+(n:O)))
      refine ⟨C.limit,?_⟩
      rw [Stack.fullRefs,Stack.refs,List.append_nil,e,segPrefix]
      exact principal_segment_ts C.valid pe lo le_rfl
  | push p x =>
    let U : Scope p.fullRefs := ⟨C,p,L.1,rfl⟩
    rw [Stack.fullRefs,Stack.refs,← List.append_assoc]
    exact (head_scope_code U (epsP₁₉ L.2.1) L.2.2.1.le L.2.2.2.2.2
      (.inr ⟨L.2.2.1,L.2.1⟩)).1

theorem scope_nu_code {r : List O} (S : Scope r) (ne : r≠[]) {x : O}
    (xp : IsAddPrincipal x) (x1 : 1 < x) (xm : x ≤ S.stack.μ) : IsExtTS (r++[x]) := by
  have a : r.getLast?=some S.stack.base :=
    (congrArg List.getLast? S.refs).symm.trans (stack_last_full S.stack (S.refs.symm ▸ ne))
  have last : r.getLast ne=S.stack.base := Option.some.inj ((List.getLast?_eq_some_getLast ne).symm.trans a)
  have e : r=r.dropLast++[S.stack.base] :=
    (List.dropLast_append_getLast ne).symm.trans (congrArg (fun z => r.dropLast++[z]) last)
  have A : IsLamRS S.block.limit r := Eq.mp (congrArg (IsLamRS S.block.limit) S.refs)
    (S.stack.refs_lam S.legal)
  have B := Eq.mp (congrArg (IsLamRS S.block.limit) e) A
  refine ⟨S.block.limit,Eq.mpr (congrArg (fun q => IsLamTS S.block.limit (q++[x])) e) ?_⟩
  exact (nu_domain B _).2 ⟨xp,x1,xm.trans_eq (stack_mu S.legal (S.refs.symm ▸ ne))⟩

private theorem lex_snoc (r : List O) (x : O) : SeqLexLT r (r++[x]) := by
  unfold SeqLexLT
  induction r with
  | nil => exact .nil
  | cons a r ih => exact .cons ih

theorem local_nu_base_floor {r : List O} (S : Scope r) (ne : r≠[]) (κ dp : O→O) :
    ∀ x ≤ S.stack.μ, eval r ≤ fullNu r S.stack.base κ dp x := by
  intro x
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro xm
    rw [fullNu.eq_def]
    split
    · exact le_rfl
    split
    · rename_i P
      exact ((repaired.2.2.2.1 _ _ (scope_reference_ts S ne) (scope_nu_code S ne P.1 P.2 xm)).1
        (lex_snoc r x)).le
    split
    · rename_i A
      have z := (lt_add_one A.choose).trans_eq A.choose_spec.symm
      exact (ih _ z (z.le.trans xm)).trans (le_self_add.trans le_self_add)
    dsimp only
    split
    · rename_i H
      exact (ih _ H.1 (H.1.le.trans xm)).trans (le_self_add.trans le_self_add)
    · exact le_rfl

theorem operator_nu_base_floor {r : List O} {x : O} (V : ValidNu r x) :
    eval r ≤ fixedOps.nu r x := by
  obtain ⟨S,ne,xm⟩ := V
  change eval r ≤ trackingNu r x
  have E : r≠[] ∧ Nonempty (Scope r) := ⟨ne,⟨S⟩⟩
  rw [trackingNu,dif_pos E]
  dsimp only
  have es : Classical.choice E.2=S := scope_unique ne _ _
  rw [es,if_pos xm]
  exact local_nu_base_floor S ne _ _ x xm

theorem nonfinal_tail_is_eval (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {i j : ℕ} (il : 1 ≤ i) (ih : i ≤ c.rows.length)
    (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length) :
    tailValue fixedOps c.rows i j=eval (rs c.rows i j) := by
  let r := rs c.rows i j
  let x := endpoint c.rows i j
  have ce : IsEps x := (edge_current G.1.1 il ih jl jh).1
  have nr : r≠[] := by change rs c.rows i j≠[]; rw [rs_append il jl jh.le]; simp
  have ct : CountableGrid c.rows := by
    intro k v kl kh vl vh
    have R : rowAt c.rows k∈c.rows := List.mem_of_getElem? (row_lookup kl kh)
    have M : nth c.rows k v∈rowAt c.rows k := by rw [nth_current kl kh vl vh]; exact List.getElem_mem _
    exact G.2.2 _ R _ M
  have u0 : nth c.rows i j≠0 := by
    apply (good_regular c G.1 nz).pos _ (List.mem_of_getElem? (row_lookup il ih))
    rw [nth_current il ih jl jh.le]
    exact List.getElem_mem _
  have xc : x < ω₁ := (tEnd_le u0).trans_lt (ct i j il ih jl jh.le)
  by_cases h : j=1
  · subst j
    have J : i-1+1=i := by omega
    have lo := unit_le_head G T nz (i := i-1) (by omega)
    rw [J] at lo
    obtain ⟨⟨l,L,A⟩,cap⟩ := (refs_admissibility c G.1 G.2.1 i il ih).1
    obtain ⟨S,B,C⟩ := Scope.ofAnchor L A (lo.trans_lt xc)
    have xB : (unit c.rows i).value < x := G.1.2.2.1 i il ih jh
    have H := head_scope_code S (epsP₁₉ ce) (B ▸ lo) (cap.trans_eq C.symm) (.inr ⟨B ▸ xB,ce⟩)
    have E := actual_head_kappa c G T nz (i := i-1) (by omega)
    rw [J] at E
    rw [E,H.2]
    exact congrArg eval (rs_append il le_rfl jh.le).symm
  · let k := j-1
    have E : k+1=j := by dsimp [k]; omega
    have kl : 1 ≤ k := by dsimp [k]; omega
    have kh : k < (rowAt c.rows i).length := by dsimp [k]; omega
    have V : ValidNu (ers c.rows i (k+1)) x := by
      apply valid_tail_nu G.1 G.2.1 ct il ih kl kh
      rw [E]
      exact tEnd_le u0
    obtain ⟨S,ne,xm⟩ := V
    have U : fixedOps.nu (ers c.rows i (k+1)) x = nuPrincipal (ers c.rows i (k+1)) x :=
      fixed_nu_principal ne S xm (epsP₁₉ ce) (one_lt_of_eps ce)
    have W : ers c.rows i j=rs c.rows i k := by rw [← E]; exact ers_row_entry _ il kl
    rw [E] at U
    unfold tailValue evalArgument
    rw [if_neg h]
    change fixedOps.nu (ers c.rows i j) x=_
    rw [U,W,nuPrincipal]
    exact congrArg eval (rs_append il jl jh.le).symm

#print axioms scope_reference_ts
#print axioms operator_nu_base_floor
#print axioms nonfinal_tail_is_eval
end
end LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
