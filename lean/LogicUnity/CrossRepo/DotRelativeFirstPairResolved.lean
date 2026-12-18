import LogicUnity.CrossRepo.DotRelativeFirstPairExact
import LogicUnity.CrossRepo.RelativeBelowEpsilon

namespace LogicUnity.CrossRepo.DotRelativeFirstPairResolved
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel2_le_rel1)
open DotRelativeFirstPair
open DotRelativeFirstPairBoundary
open DotRelativeFirstPairKappaInputs
open DotRelativeFirstPairExact
open RelativeBelowEpsilon (NextEps exists_nextEps)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotWilkenHeight

/-- The actual unconditional first-pair law for Carlson's relative rows.
Links 2 and 3 are imported Lean results, not assumed interfaces. -/
theorem firstPair_nextEps {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d) :
    ProperPair ρ (d*ω) (d*(ω+1)) ∧
      ∀ a b, ProperPair ρ a b → d*ω≤a ∧ d*(ω+1)≤b := by
  obtain ⟨g,eqPow⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
  have Pow : ∃ g : O, ρ=(ω:O)^g := ⟨g,eqPow.symm⟩
  have F : FirstEpsOver ρ d := ⟨hρ,Pow,H.1,H.2.1,fun y yd hy=>
    le_of_not_gt (fun ry=>H.2.2 y ry yd hy)⟩
  apply firstPair_at_firstEps F
  intro y pos yd reaches
  have rootPos := relRoot_pos hρ.pos pos
  obtain ⟨V,_,short⟩ := RelativeBelowEpsilon.min1_short_below_nextEps hρ H
    (relRoot_minimal hρ.pos) ((relRoot_le (DotAnswerCoreWall.rel1_refl ρ y)).trans_lt yd)
  have bound := V.2 reaches
  rcases short with eq|lt
  · exact (lt_add_of_pos_right _ rootPos).not_ge (bound.trans_eq eq)
  · exact lt.not_ge bound

theorem exists_firstPair_at_epsilon {ρ : O} (hρ : AddIndec ρ) :
    ∃ d, NextEps ρ d ∧ ProperPair ρ (d*ω) (d*(ω+1)) ∧
      ∀ a b, ProperPair ρ a b → d*ω≤a ∧ d*(ω+1)≤b := by
  obtain ⟨d,H⟩ := exists_nextEps ρ
  exact ⟨d,H,firstPair_nextEps hρ H⟩

#print axioms firstPair_nextEps
#print axioms exists_firstPair_at_epsilon
end LogicUnity.CrossRepo.DotRelativeFirstPairResolved
