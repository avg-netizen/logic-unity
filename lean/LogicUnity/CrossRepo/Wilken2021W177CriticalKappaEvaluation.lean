import LogicUnity.CrossRepo.Wilken2021W176CriticalReferenceRecovery

namespace LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval kappa_closed_upper kappa_fixes_upsilon)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W129AllSegmentWideInitial
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
open LogicUnity.CrossRepo.Wilken2021W163KappaUnitFallback
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W169NuBaseFloor
open LogicUnity.CrossRepo.Wilken2021W175RetainedCriticalDepth
open LogicUnity.CrossRepo.Wilken2021W176CriticalReferenceRecovery
noncomputable section

private theorem push_strict_refs {C : Block} {p : Stack C} {x : O}
    (L : p.Legal) (up : p.base < x) :
    (.push p x : Stack C).fullRefs.filter (fun b => decide (b<x))=p.fullRefs := by
  have E : (.push p x : Stack C).fullRefs=p.fullRefs++[x] := by simp [Stack.fullRefs,Stack.refs,List.append_assoc]
  rw [E,List.filter_append]
  have F : p.fullRefs.filter (fun b => decide (b<x))=p.fullRefs := by
    apply List.filter_eq_self.2
    intro a am
    exact decide_eq_true ((fullrefs_le_base L am).trans_lt up)
  simp [F]

theorem local_kappa_at_stack_base {C : Block} (r : Stack C) (L : r.Legal) (ne : r.fullRefs≠[])
    (E : IsEps r.base) :
    let s : State C := ⟨r,r.base,L,stack_base_cap L,lt_infOp (r.baseE L)⟩
    (localCountableFix s).1=eval r.fullRefs := by
  cases r with
  | unit =>
    let s : State C := ⟨.unit,C.floor,L,stack_base_cap L,lt_infOp (Stack.baseE L)⟩
    have nz : C.width≠0 := by
      intro z
      simp [Stack.fullRefs,Stack.refs,z,segPrefix] at ne
    obtain ⟨n,Z⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have root : C.floor=upsilon (C.limit+(n:O)+1) := by
      rw [Block.floor,Z,Nat.cast_succ,← add_assoc,
        max_eq_left (one_lt_of_eps (upsilon_succ_eps _)).le]
    have V := kappa_closed_upper C.valid n
    rw [kappa_fixes_upsilon,← root] at V
    change (localCountableFix s).1=eval (Stack.unit : Stack C).fullRefs
    rw [principal_outside_scope s (epsP₁₉ E) (show s.x≤C.floor from le_rfl),
      paperGlobalPrincipal,if_pos ⟨_,root.symm⟩]
    change C.floor=eval (Stack.unit : Stack C).fullRefs
    simpa [Stack.fullRefs,Stack.refs,Z,segPrefix,← add_assoc,← root] using V.symm
  | push p x =>
    let u : State C := ⟨.push p x,x,L,stack_base_cap L,lt_infOp (.inr L.2.1)⟩
    let v : State C := ⟨p,x,L.1,L.2.2.2.2.2,L.2.2.2.1⟩
    let S : Scope p.fullRefs := ⟨C,p,L.1,rfl⟩
    have lo := (p.floor_le L.1).trans_lt L.2.2.1
    have F := push_strict_refs L.1 L.2.2.1
    have FV : p.fullRefs.filter (fun b => decide (b<x))=p.fullRefs := by
      apply List.filter_eq_self.2
      intro a am
      exact decide_eq_true ((fullrefs_le_base L.1 am).trans_lt L.2.2.1)
    have eq := principal_same_strict_refs u v rfl (epsP₁₉ E) lo lo (F.trans FV.symm)
    have H := (head_scope_code S (epsP₁₉ E) L.2.2.1.le L.2.2.2.2.2 (.inr ⟨L.2.2.1,E⟩)).2
    change fixedOps.kappa p.fullRefs v.x=eval (p.fullRefs++[x]) at H
    rw [operator_principal_state S v rfl (epsP₁₉ E)] at H
    exact eq.trans (by simpa [Stack.fullRefs,Stack.refs,List.append_assoc] using H)

theorem tracking_pair_from_state {C : Block} (s : State C) (ne : s.stack.fullRefs≠[]) :
    trackingPair s.stack.fullRefs s.x=localCountableFix s := by
  let S : Scope s.stack.fullRefs := ⟨C,s.stack,s.legal,rfl⟩
  let N : Nonempty (Scope s.stack.fullRefs) := ⟨S⟩
  have Q : Classical.choice N=S := scope_unique ne _ _
  rw [trackingPair,if_neg ne,dif_pos N,Q,scopeFix,dif_pos ⟨s.cap,s.inside⟩]

theorem critical_kappa_at_mark (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {p : Pos} (P : CriticalAt c.rows p)
    {C : Block} (s : State C)
    (end_mark : tEnd s.x=endpoint c.rows (p.1+1) (p.2+1))
    (x0 : s.x≠0)
    (keep : tEnd s.x∈s.stack.bases)
    (refs : s.stack.fullRefs.filter (fun b => decide (b≤tEnd s.x)) =
      markRefs c.rows (p,endpoint c.rows (p.1+1) (p.2+1))) :
    let d := (trackingPair s.stack.fullRefs s.x).1
    (trackingPair s.stack.fullRefs s.x).2=0 ∧
      tEnd d=tailValue fixedOps c.rows (p.1+1) (p.2+1) := by
  let a := tEnd s.x
  let i := p.1+1
  let j := p.2+1
  let r := rs c.rows i j
  obtain ⟨u,v,U,V,_⟩ := P.1.1
  obtain ⟨row,R,jh⟩ := dom_iff_row.1 (show (p.1,p.2+1)∈dom c.rows from by
    change (entryAt _ _ _).isSome=true; rw [V]; rfl)
  have I := (List.getElem?_eq_some_iff.1 R).choose
  have A : rowAt c.rows i=row := by simp [i,rowAt,R]
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := by dsimp [i]; omega
  have jl : 1 ≤ j := by simp [j]
  have J : j < (rowAt c.rows i).length := A.symm ▸ jh
  have E : IsEps a := by change IsEps (tEnd s.x); rw [end_mark]; exact (edge_current G.1.1 il ih jl J).1
  have n : r≠[] := by change rs c.rows i j≠[]; rw [rs_append il jl J.le]; simp
  have H : s.stack.fullRefs≠[] := by intro h; rw [h,List.filter_nil] at refs; exact n refs.symm
  obtain ⟨d,D,W⟩ := (refs_admissibility c G.1 G.2.1 i il ih).2 j jl J
  change Anchored d r (endpoint c.rows i j) at W
  rw [← end_mark] at W
  have ct : a < ω₁ := (tEnd_le x0).trans_lt
    (s.inside.trans (infOp_lt_omega1 (s.stack.baseE s.legal) (s.stack.countable_base s.legal)))
  obtain ⟨S,B,_⟩ := Scope.ofAnchor D W ct
  let o : State S.block := ⟨S.stack,S.stack.base,S.legal,stack_base_cap S.legal,lt_infOp (S.stack.baseE S.legal)⟩
  let q := s.cut a (tEnd_le x0)
  have F : o.stack.fullRefs=q.stack.fullRefs.filter (fun b => decide (b≤q.x)) := S.refs.trans refs.symm
  have U := principal_exact_filter q o B.symm (epsP₁₉ E) (S.stack.floor_le S.legal) F
  have ev := local_kappa_at_stack_base S.stack S.legal (S.refs.symm ▸ n) (B.symm ▸ E)
  change (localCountableFix o).1=eval o.stack.fullRefs at ev
  have ev' : (localCountableFix q).1=eval r := U.trans (ev.trans (congrArg eval S.refs))
  obtain ⟨zero,endv⟩ := fixed_tail_of_retained_epsilon s x0 E keep
  rw [tracking_pair_from_state s H]
  exact ⟨zero,endv.trans (ev'.trans (nonfinal_tail_is_eval c G T nz il ih jl J).symm)⟩

#print axioms local_kappa_at_stack_base
#print axioms tracking_pair_from_state
#print axioms critical_kappa_at_mark
end
end LogicUnity.CrossRepo.Wilken2021W177CriticalKappaEvaluation
