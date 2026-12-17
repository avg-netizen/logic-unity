import LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
namespace LogicUnity.CrossRepo.Wilken2021W163KappaUnitFallback
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval kappaCut localKappaPrincipal kappaPrincipal kappa_fixes_upsilon kappa_closed_upper kappa_equals_segment_eval)
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
open LogicUnity.CrossRepo.Wilken2021W126DestinationUnitIdentification
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
noncomputable section

theorem principal_no_interior {C : Block} (s : State C) (P : IsAddPrincipal s.x)
    (no : ∀ b∈s.stack.refs,s.x≤b) :
    (localCountableFix s).1=paperGlobalPrincipal s.x := by
  by_cases l : C.floor < s.x
  · have seg : upsilonSeg s.x=(C.limit,C.width) := upsilonSeg_unique C.valid
      ((le_max_left _ _).trans l.le)
      ((s.inside.trans_eq (s.stack.shared_inf s.legal)).trans_eq (upsilon_add_one _).symm)
    have K : globalCut s.x=segPrefix C.limit C.width := by
      unfold globalCut
      rw [seg]
      cases h : C.width with
      | zero => rfl
      | succ n =>
        change (if s.x=upsilon (C.limit+↑(n+1 : ℕ)) then segPrefix C.limit n else segPrefix C.limit (n+1))=_
        have x : s.x≠upsilon (C.limit+↑(n+1 : ℕ)) := fun e =>
          l.not_ge (by rw [e,Block.floor,h]; exact le_max_left _ _)
        exact if_neg x
    have A : (segPrefix C.limit C.width).filter (fun b => decide (b < s.x))=segPrefix C.limit C.width := by
      apply List.filter_eq_self.2
      intro a am
      exact decide_eq_true (((segprefix_root _ _ _ am).2.trans (le_max_left _ _)).trans_lt l)
    have B : s.stack.refs.filter (fun b => decide (b < s.x))=[] := by
      apply List.filter_eq_nil_iff.2
      intro a m
      simp [(no a m).not_gt]
    rw [repaired_principal_cut s P,activeCut,if_pos l,global_formula P,K,Stack.fullRefs,List.filter_append,A,B,List.append_nil]
  · exact principal_outside_scope s P (le_of_not_gt l)

theorem principal_exact_filter {C D : Block} (s : State C) (t : State D)
    (sx : s.x=t.x) (P : IsAddPrincipal s.x) (lo : D.floor ≤ t.x)
    (F : t.stack.fullRefs=s.stack.fullRefs.filter (fun b => decide (b ≤ s.x))) :
    (localCountableFix s).1=(localCountableFix t).1 := by
  by_cases A : C.floor < s.x
  · have eq : C.floor=D.floor :=
      (floor_of_interval A.le (s.inside.trans_eq (s.stack.shared_inf s.legal))).symm.trans
        (sx.symm ▸ floor_of_interval lo (t.inside.trans_eq (t.stack.shared_inf t.legal)))
    have B : D.floor<t.x := eq ▸ sx ▸ A
    refine principal_same_strict_refs s t sx P A B ?_
    rw [F,← sx,List.filter_filter]
    apply congrArg (fun f => s.stack.fullRefs.filter f)
    funext b
    by_cases h : b<s.x
    · simp [h,h.le]
    · simp [h]
  · have G : ∀ b∈t.stack.refs,t.x≤b := by
      intro b bm
      have B : b∈t.stack.fullRefs := List.mem_append_right _ bm
      rw [F,List.mem_filter,Stack.fullRefs,List.mem_append] at B
      rcases B.1 with rt | inte
      · exact (inner_ref_not_root t.legal bm (segprefix_root _ _ _ rt).1).elim
      · exact ((inner_ref_data s.legal b inte).1.not_ge
          ((of_decide_eq_true B.2).trans (le_of_not_gt A))).elim
    rw [principal_outside_scope s P (le_of_not_gt A),principal_no_interior t (sx ▸ P) G,sx]

theorem operator_principal_state {r : List O} (S : Scope r) (s : State S.block)
    (E : s.stack=S.stack) (P : IsAddPrincipal s.x) :
    fixedOps.kappa r s.x=(localCountableFix s).1 := by
  by_cases z : r=[]
  · have M : s.stack.fullRefs=[] := by rw [E,S.refs,z]
    have ct : s.x < ω₁ := s.inside.trans (infOp_lt_omega1 (s.stack.baseE s.legal) (s.stack.countable_base s.legal))
    have no : ∀ b∈s.stack.refs,s.x≤b := by
      intro b m
      have Z : b∈s.stack.fullRefs := List.mem_append_right _ m
      simp [M] at Z
    calc
      fixedOps.kappa r s.x = fixedOps.kappa [] s.x := congrArg (fun w => fixedOps.kappa w s.x) z
      _ = paperGlobalPrincipal s.x := fixed_kappa_global _ ct P
      _ = (localCountableFix s).1 := (principal_no_interior s P no).symm
  · have C : Classical.choice (show Nonempty (Scope r) from ⟨S⟩)=S := scope_unique z _ _
    change (trackingPair r s.x).1=_
    rw [trackingPair,if_neg z,dif_pos (show Nonempty (Scope r) from ⟨S⟩),C,scopeFix]
    have F : s.x ≤ S.stack.cap ∧ s.x < infOp S.stack.base := by rw [← E]; exact ⟨s.cap,s.inside⟩
    rw [dif_pos F]
    cases s with
    | mk st x L cap I => cases E; rfl

theorem operator_closed_roof {r : List O} (S : Scope r) (u : S.stack=.unit) :
    fixedOps.kappa r (infOp S.stack.base)=paperGlobalPrincipal (infOp S.stack.base) := by
  let x := infOp S.stack.base
  have ct : x < ω₁ := infOp_lt_omega1 (S.stack.baseE S.legal) (S.stack.countable_base S.legal)
  have root : x∈range upsilon := ⟨_,(upsilon_add_one (S.block.limit+(S.block.width:O))).trans
    (S.stack.shared_inf S.legal).symm⟩
  have P : IsAddPrincipal x := epsP₁₉ (opow_infOp (S.stack.baseE S.legal))
  by_cases z : r=[]
  · exact (congrArg (fun w => fixedOps.kappa w x) z).trans (fixed_kappa_global _ ct P)
  · have C : Classical.choice (show Nonempty (Scope r) from ⟨S⟩)=S := scope_unique z _ _
    change (trackingPair r x).1=paperGlobalPrincipal x
    rw [trackingPair,if_neg z,dif_pos (show Nonempty (Scope r) from ⟨S⟩),C,scopeFix,
      dif_neg (fun h => lt_irrefl _ h.2),if_pos ⟨rfl,u⟩,paperGlobalPrincipal,if_pos root]

#print axioms principal_no_interior
#print axioms principal_exact_filter
#print axioms operator_principal_state
#print axioms operator_closed_roof
end
end LogicUnity.CrossRepo.Wilken2021W163KappaUnitFallback
