import LogicUnity.CrossRepo.Wilken2021W179WideProperExtension
namespace LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents (eval)
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W87CheckedTrackingOperands
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W162PrincipalKappaPruning
noncomputable section

theorem evalCut_positive {x : O} (p : IsAddPrincipal x) (q : List O) :
    0 < evalCut q x := by
  unfold evalCut
  split
  · have nt : mnfTail x ≠ 0 := by
      intro E
      have M := mnf_split p
      rw [E,mul_zero] at M
      exact p.2 M.symm
    exact mul_pos (Wilken2021W25Evaluator.evalO_isAddPrincipal q).2.bot_lt nt.bot_lt
  · exact (Wilken2021W25Evaluator.evalO_isAddPrincipal (q++[x])).2.bot_lt

theorem local_kappa_positive {C : Block} (s : State C) (nz : s.x≠0) :
    0 < (localCountableFix s).1 := by
  induction s using (@wfCalls C).induction with
  | h s ih =>
    by_cases p : IsAddPrincipal s.x
    · rw [repaired_principal_cut s p]
      exact evalCut_positive p _
    · let K := chosenCut s nz p
      let ds := cutCall s K.d K.dle K.d_smaller
      have H : 0 < (localCountableFix ds.dst).1 := ih ds.dst ds.smaller K.dpos.ne'
      have S := fixed_sum (fun y hy => (globalFix y (hy.trans C.small)).2) s nz p
      unfold localCountableFix
      rw [S]
      change 0 < (localCountableFix (s.cut K.g K.gle)).total + (localCountableFix ds.dst).1
      exact H.trans_le le_add_self

theorem tracking_kappa_positive {r : List O} {x : O} (V : ValidKappa r x) (nz : x≠0) :
    0 < (trackingPair r x).1 := by
  rcases V with ⟨rfl,B⟩ | ⟨S,ne,V⟩
  · rw [trackingPair,if_pos rfl,dif_pos B,globalFix_unfold B nz]
    exact local_kappa_positive _ nz
  · let N : Nonempty (Scope r) := ⟨S⟩
    have Q : Classical.choice N=S := scope_unique ne _ _
    rw [trackingPair,if_neg ne,dif_pos N,Q,scopeFix]
    split
    · exact local_kappa_positive _ nz
    · rename_i H
      rcases V with B|B
      · exact (H B).elim
      · rw [if_pos B]
        exact nz.bot_lt

#print axioms evalCut_positive
#print axioms local_kappa_positive
#print axioms tracking_kappa_positive
end
end LogicUnity.CrossRepo.Wilken2021W180PositiveKappa
