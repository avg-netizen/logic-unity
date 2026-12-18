import LogicUnity.CrossRepo.DotWilkenHeightForkNormalization

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCanonicalValueLimit

noncomputable abbrev firstNativeHighBase : O := valueIndex RnGammaZero.g0Canon

theorem firstNativeHigh_exact {R : Rows} (hR : presents (·≤2) false R) :
    let α := firstNativeHighBase
    IsLeast {β : O | β<A ∧ (ω:O)^β=β ∧ β<muVal R β} α ∧
      muVal R α=α*ω ∧ lhVal α=α*α*(ω+1)+α := by
  let α := firstNativeHighBase
  have aa : α<A := valueIndex_lt_answer _
  obtain ⟨ep,nt,early,E⟩ := canonical_fork_self_exceeds hR
  change (ω:O)^α=α at ep
  have L : lhVal α=α*α*(ω+1)+α := (lhVal_valueIndex RnGammaZero.g0Canon).trans E
  have M : IsLeast {β : O | β<A ∧ (ω:O)^β=β ∧ β<muVal R β} α :=
    ⟨⟨aa,ep,nt⟩,fun β B=> le_of_not_gt (fun e=> (B.2.2).not_ge (early β e B.2.1))⟩
  refine ⟨M,le_antisymm ?_ (mu_self_exceeds_to_mul_omega hR aa ep nt),L⟩
  by_contra! excess
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kap := first_self_exceeding_kappa_fixed hR aa ep early
  have ⟨_,_,_,_,edge⟩ := first_self_exceeding_G0_diagram hR aa ep nt early
  have edge' : R 2 (nuVal R α (α*ω)) (lhVal α) := by
    rw [nuVal_at_self_exceeding_mul_omega hR aa ep nt,kap,L]
    exact edge
  have le := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai excess.le).1 edge').1.2
  have e := nuVal_succ_eq_lh2_add_kappa hR a1 aa ai excess
  have tail := (nuVal_mem_nuSet hR a1 aa ai (Order.add_one_le_of_lt excess)).1.2
  rw [e] at tail
  exact (lt_add_of_pos_right _ (zero_lt_one.trans (native_kappa_gt_one hR aa ep))).not_ge
    (tail.trans le)

theorem firstNativeHigh_eq_gamma0_iff {R : Rows} (hR : presents (·≤2) false R) :
    firstNativeHighBase=Γ₀ ↔ (Γ₀:O)<muVal R Γ₀ := by
  obtain ⟨P,E,_⟩ := firstNativeHigh_exact hR
  have hA := RnGammaZero.gamma0_lt_canonicalAnswer
  have ep := RnGammaZero.omega0_opow_gamma0
  have low := gamma0_le_of_first_self_exceeding hR P.1.1 P.1.2.1 P.1.2.2
    (fun β B F=> le_of_not_gt (fun excess=> B.not_ge (P.2 ⟨B.trans P.1.1,F,excess⟩)))
  refine ⟨fun e=>e ▸ P.1.2.2,fun h=> (P.2 ⟨hA,ep,h⟩).antisymm low⟩

theorem firstNativeHigh_eq_gamma0_iff_fork_at_printed_points {R : Rows}
    (hR : presents (·≤2) false R) :
    let α : O := Γ₀
    firstNativeHighBase=α ↔
    Fork02 R (α*α*ω) (α*α*(ω+1)) (α*α*(ω+1)+α) := by
  change firstNativeHighBase=Γ₀ ↔ _
  constructor
  · intro E
    obtain ⟨P,_,_⟩ := firstNativeHigh_exact hR
    have early (β : O) (B : β<firstNativeHighBase) (F : (ω:O)^β=β) : muVal R β≤β :=
      le_of_not_gt (fun h=> B.not_ge (P.2 ⟨B.trans P.1.1,F,h⟩))
    rw [←E]
    exact first_self_exceeding_G0_diagram hR P.1.1 P.1.2.1 P.1.2.2 early
  · intro f
    obtain ⟨P,_,L⟩ := firstNativeHigh_exact hR
    have low := gamma0_le_of_first_self_exceeding hR P.1.1 P.1.2.1 P.1.2.2
      (fun β B F=> le_of_not_gt (fun excess=> B.not_ge (P.2 ⟨B.trans P.1.1,F,excess⟩)))
    have h := g0Value_le_of_fork hR f
    have a := canonical_fork_self_exceeds hR
    dsimp only at a
    rw [a.2.2.2] at h
    change firstNativeHighBase*firstNativeHighBase*(ω+1)+firstNativeHighBase≤_ at h
    apply le_antisymm _ low
    by_contra! big
    have gg : ((Γ₀:O)*Γ₀)*(ω+1)≤
        firstNativeHighBase*firstNativeHighBase*(ω+1) :=
      mul_le_mul_left (mul_le_mul' low low) _
    exact (add_lt_add_of_le_of_lt gg big).not_ge h

#print axioms firstNativeHigh_exact
#print axioms firstNativeHigh_eq_gamma0_iff
#print axioms firstNativeHigh_eq_gamma0_iff_fork_at_printed_points
end LogicUnity.CrossRepo.DotWilkenHeight
