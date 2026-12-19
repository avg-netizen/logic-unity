import LogicUnity.CrossRepo.DotWilkenBridgePaperEnumeration

namespace LogicUnity.CrossRepo.DotWilkenBridgeRecurrenceInterface
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open Wilken2021W54TrackingEvaluation
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence
open DotWilkenBridgePaperEnumeration

private noncomputable abbrev v (a : O) := coreOps.nu [a]

/-- An alternative to the global tracking-chain predecessor
classification. The successor test is only asked at verified
native ν starts, and neither equality nor inclusion of domains
is assumed. -/
structure PaperNuWallTests (R : Rows) (a : O) : Prop where
  zero : v a 0=kappaVal R a
  step : ∀ b<muBase 1 a, v a b∈NuSet R a →
    v a (b+1)=lh2 R (v a b)+kappaVal R a
  limit : ∀ b≤muBase 1 a, Order.IsSuccLimit b →
    v a b=⨆ c : Set.Iio b, v a c.val
  bounded : ∀ b≤muBase 1 a, v a b≤lhVal a
  terminal : lhVal a<lh2 R (v a (muBase 1 a))+kappaVal R a

theorem agree_on_common_domain_of_wall_tests {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (e : IsEps a)
    (W : PaperNuWallTests R a) :
    ∀ b≤muBase 1 a, b≤muVal R a → nuVal R a b=v a b := by
  obtain ⟨a1,ai⟩ := admissible_epsilon e
  intro b
  induction b using Ordinal.limitRecOn with
  | zero =>
    intro U V
    exact (nuVal_zero hR a1 aA ai).trans W.zero.symm
  | add_one c IH =>
    intro U V
    have cW := (lt_add_one _).trans_le U
    have cN := (lt_add_one _).trans_le V
    have T := IH cW.le cN.le
    have H := W.step c cW (T ▸ nuVal_mem_nuSet hR a1 aA ai cN.le)
    rw [←T] at H
    exact (nuVal_succ_eq_lh2_add_kappa hR a1 aA ai cN).trans H.symm
  | limit c hc IH =>
    intro U V
    rw [nuVal_isLimit_eq_iSup hR a1 aA ai hc V, W.limit c U hc]
    congr 1
    funext z
    exact IH z.val z.2 (z.2.le.trans U) (z.2.le.trans V)

theorem arith_enumeration_of_wall_tests {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (e : IsEps a)
    (W : PaperNuWallTests R a) : PaperNuEnumeration R a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon e
  have F := agree_on_common_domain_of_wall_tests hR aA e W
  have E : muVal R a=muBase 1 a := by
    apply le_antisymm
    · by_contra! lt
      have T := F _ le_rfl lt.le
      have L := nuVal_succ_eq_lh2_add_kappa hR a1 aA ai lt
      rw [T] at L
      have B := (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt lt)).1.2
      exact W.terminal.not_ge (L.symm ▸ B)
    · by_contra! lt
      have T := F _ lt.le le_rfl
      have N := nuVal_mem_nuSet hR a1 aA ai (ξ:=muVal R a) le_rfl
      have L := W.step _ lt (T ▸ N)
      rw [←T] at L
      have B := W.bounded _ (Order.add_one_le_of_lt lt)
      exact (lhVal_lt_lh2_muVal_add_kappa hR a1 aA ai).not_ge (L.symm ▸ B)
  refine ⟨?_,?_,?_⟩
  · intro b H
    have G : b≤muVal R a := E.symm ▸ H
    change v a b∈NuSet R a
    exact (F b H G) ▸ nuVal_mem_nuSet hR a1 aA ai G
  · intro b c bc C
    have B := bc.le.trans C
    have nc : c≤muVal R a := E.symm ▸ C
    have nb := bc.le.trans nc
    change v a b<v a c
    rw [←F b B nb,←F c C nc]
    exact (nuVal_lt_nuVal_iff hR a1 aA ai nb nc).2 bc
  · intro x X
    obtain ⟨b,H,U⟩ := nuVal_surj hR a1 aA ai X
    have B : b≤muBase 1 a := E ▸ H
    exact ⟨b,B,(F b B H).symm.trans U⟩

set_option pp.fullNames true in
#print axioms agree_on_common_domain_of_wall_tests
set_option pp.fullNames true in
#print axioms arith_enumeration_of_wall_tests
end LogicUnity.CrossRepo.DotWilkenBridgeRecurrenceInterface
