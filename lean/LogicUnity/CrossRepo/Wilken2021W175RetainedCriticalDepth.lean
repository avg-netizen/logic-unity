import LogicUnity.CrossRepo.Wilken2021W174NoCriticalDepthRepair

namespace LogicUnity.CrossRepo.Wilken2021W175RetainedCriticalDepth
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W118FilteredScopeLength
open LogicUnity.CrossRepo.Wilken2021W153CriticalAncestryTransfer
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
noncomputable section

private theorem eps_mnf {x : O} (e : IsEps x) : mnfFactors x=[x] := by
  apply mnf_unique (mnf_normal x)
  · exact ⟨by simp,by simp [epsMult₁₉ e,epsP₁₉ e]⟩
  · simp [mnf_prod (epsP₁₉ e)]

theorem kappa_epsilon_principal {C : Block} (s : State C) (e : IsEps s.x) :
    IsAddPrincipal (localCountableFix s).1 := by
  rw [repaired_principal_cut s (epsP₁₉ e),evalCut,eps_mnf e]
  simp only [List.length_singleton,lt_irrefl,and_false,if_false]
  exact LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO_isAddPrincipal _

theorem repaired_lower_depth {C : Block} (s : State C) (P : IsAddPrincipal s.x)
    (one : 1 < s.x) (low : s.x < s.stack.base) (fl : C.floor ≤ s.x) :
    (localCountableFix s).2=(localCountableFix (parentCall s fl low).dst).2 := by
  have ns : ¬(s.x=1 ∨ s.x=s.stack.base) := not_or_intro one.ne' low.ne
  rw [localCountableFix,localFix_unfold,repairedBody,body]
  simp [selectPlan,P.2,P,ns,low,fl,localCountableFix]

theorem base_epsilon_depth_zero {C : Block} (s : State C) (e : IsEps s.x) (M : s.x∈s.stack.bases) :
    (localCountableFix s).2=0 := by
  induction s using wfCalls.induction with
  | h s ih =>
    rcases (s.stack.bases_le s.legal s.x M).eq_or_lt with eq | lt
    · have P : IsAddPrincipal s.stack.base := eq ▸ epsP₁₉ e
      rw [localCountableFix,localFix_unfold,repairedBody,body]
      simp [selectPlan,P.2,P,eq]
    · have floor : C.floor ≤ s.x := (mem_bases_iff.1 M).elim (fun h => h.ge)
        (fun h => (inner_ref_data s.legal _ h).1.le)
      let q := parentCall s floor lt
      have H : q.dst.x=s.x ∧ s.x∈q.dst.stack.bases := by
        rcases s with ⟨r,x,ok,cap,inside⟩
        cases r with
        | unit => exact (lt.not_ge floor).elim
        | push p a =>
          change x < a at lt
          change x∈a::p.bases at M
          have W := (List.mem_cons.1 M).resolve_left lt.ne
          exact ⟨rfl,W⟩
      exact (repaired_lower_depth s (epsP₁₉ e) (one_lt_of_eps e) lt floor).trans
        (ih q.dst q.smaller (H.1.symm ▸ e) (H.1.symm ▸ H.2))

private theorem tEnd_zero : tEnd (0:O)=0 := by
  have no : ¬∃ a b, IsLastSplit a b (0:O) := by
    rintro ⟨a,b,H⟩
    have h : b≤a+b := le_add_self
    rw [← H.1] at h
    exact H.2.2.1 (le_antisymm h zero_le)
  simp [tEnd,lastSplit,no]

theorem fixed_tail_of_retained_epsilon {C : Block} (s : State C) (z : s.x ≠ 0)
    (ep : IsEps (tEnd s.x)) (M : tEnd s.x∈s.stack.bases) :
    (localCountableFix s).2=0 ∧
      tEnd (localCountableFix s).1=(localCountableFix (s.cut (tEnd s.x) (tEnd_le z))).1 := by
  induction s using wfCalls.induction with
  | h s ih =>
    by_cases P : IsAddPrincipal s.x
    · have es := tEnd_of_principal P.1 P.2
      have e : IsEps s.x := es ▸ ep
      have zero := base_epsilon_depth_zero s e (es ▸ M)
      have k := kappa_epsilon_principal s e
      have E : s.cut (tEnd s.x) (tEnd_le z)=s := by
        cases s
        simp only [State.cut] at *
        congr
      rw [E]
      exact ⟨zero,tEnd_of_principal k.1 k.2⟩
    · let K := chosenCut s z P
      let D := s.cut K.d K.dle
      let G := s.cut K.g K.gle
      have ed : tEnd D.x=tEnd s.x := ((tEnd_add K.g K.dpos.ne').symm.trans (congrArg tEnd K.sum_eq))
      have m : tEnd D.x∈D.stack.bases := by change tEnd D.x∈s.stack.bases; rw [ed]; exact M
      have sm : Smaller D s := Prod.Lex.left _ _ K.d_smaller
      obtain ⟨dz,de⟩ := ih D sm K.dpos.ne' (ed.symm ▸ ep) m
      have E : D.cut (tEnd D.x) (tEnd_le K.dpos.ne')=s.cut (tEnd s.x) (tEnd_le z) := by
        simp only [D,State.cut] at *
        congr
      have Dn : (localCountableFix D).1≠0 := by
        intro q
        rw [q,tEnd_zero] at de
        have ep' : IsEps (D.cut (tEnd D.x) (tEnd_le K.dpos.ne')).x := by change IsEps (tEnd D.x); rw [ed]; exact ep
        exact (kappa_epsilon_principal _ ep').2 de.symm
      have U := fixed_sum (fun y hy => (globalFix y (hy.trans C.small)).2) s z P
      change localCountableFix s=((localCountableFix G).total+(localCountableFix D).1,(localCountableFix D).2) at U
      rw [U]
      exact ⟨dz,(tEnd_add _ Dn).trans (de.trans (congrArg (fun s => (localCountableFix s).1) E))⟩

#print axioms kappa_epsilon_principal
#print axioms base_epsilon_depth_zero
#print axioms fixed_tail_of_retained_epsilon
end
end LogicUnity.CrossRepo.Wilken2021W175RetainedCriticalDepth
