import LogicUnity.CrossRepo.WilkenIntervalIncrease

/-!
# The first height without cofinal realizations
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo lt_add_cases)
open RnVeblenOmega (rowOne_refl)
open WilkenBridgeNestedForkGapMu (Ex.and)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local
  lt_veblen_zero_of_lt_gamma0)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self lastExp_zero)

set_option maxHeartbeats 900000

def cut (R : Rows) (c : O) := sInf {v | ¬Repeated R c v}

def ClosedBelow (R : Rows) (c γ : O) :=
  ∀ δ < γ, ∀ t, Repeated R c t → Repeated R c (veblen δ t)

variable {R : Rows} {c t γ v : O}

theorem cut_least (p : 0 < c) :
    IsLeast {v | ¬Repeated R c v} (cut R c) :=
  isLeast_csInf ⟨c,fun H => (lt_irrefl _ (Repeated.below H p))⟩

theorem repeated_iff (p : 0 < c) : Repeated R c v ↔ v < cut R c := by
  have H := cut_least (R:=R) p
  exact ⟨fun h => lt_of_not_ge fun g => H.1 (h.weaken g),
    fun l => by_contra fun n => l.not_ge (H.2 n)⟩

theorem cut_limit (R : Rows) (L : IsSuccLimit c) : IsSuccLimit (cut R c) := by
  have Z : Repeated R c 0 := ⟨_,flat R,often_flat _⟩
  apply Ordinal.isSuccLimit_iff.2
  refine ⟨((repeated_iff L.bot_lt).1 Z).ne',?_⟩
  intro v h
  have P := ((repeated_iff L.bot_lt).2 h.lt).plus L
  exact h.2 (Order.lt_succ v) ((repeated_iff L.bot_lt).1 P)

theorem ClosedBelow.range (D : ClosedBelow R c γ) (L : IsSuccLimit c) (g : 0 < γ) :
    ∃ s, veblen γ s = cut R c := by
  apply (mem_range_veblen g.ne').2
  intro δ h
  refine (le_antisymm ?_ (right_le_veblen δ _))
  rw [(isNormal_veblen δ).apply_of_isSuccLimit (cut_limit R L)]
  refine Ordinal.iSup_le fun v => ?_
  exact ((repeated_iff L.bot_lt).1 (D _ h _ ((repeated_iff L.bot_lt).2 v.2))).le

theorem ClosedBelow.successor (D : ClosedBelow R c γ) (L : IsSuccLimit c) (g : 0 < γ)
    (H : Repeated R c (veblen γ t)) (l : v < veblen γ (t+1)) : Repeated R c v := by
  obtain ⟨s,E⟩ := D.range L g
  have A := ((repeated_iff L.bot_lt).1 H).trans_eq E.symm
  have B := Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 A)
  exact (repeated_iff L.bot_lt).2 (l.trans_le ((veblen_le_veblen_iff_right.2 B).trans_eq E))

#print axioms repeated_iff
#print axioms cut_limit
#print axioms ClosedBelow.range
#print axioms ClosedBelow.successor

end
end LogicUnity.CrossRepo.WilkenInterval
