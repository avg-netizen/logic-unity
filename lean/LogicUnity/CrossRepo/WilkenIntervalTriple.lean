import LogicUnity.CrossRepo.WilkenIntervalAction
import LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseCut
import LogicUnity.CrossRepo.DotWilkenBridgeMarkedNativeCut

/-!
# The missing height of a marked triple is a Γ-number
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
open RnVeblenOmega (ForkPos ForkPos.lt ForkPos.rowTwo ForkPos.ex)
open DotWilkenBridgeMarkedNativeCut (cutGrid native_marked_critical_triple
  marked_critical_roof_of_self_exceeding)
open DotWilkenBridgeFirstPhaseCut (crest)
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)

/-- The middle point sees the last by row one. The two outer
edges from c both belong to row two. -/
def triple (R : Rows) : Shape :=
  fun c y => (∃ b, ForkPos R 0 c b ∧ b < y ∧ R 1 b y) ∧ R 2 c y

variable {R : Rows} {c y t : O}

theorem triple_ex (R : Rows) : Ex R (triple R) :=
  ((ForkPos.ex 0).comp (Ex.lt.guard (by decide)) (fun _ _ q => q.1.le)).guard (by decide)

theorem triple_lt (D : triple R c y) : c < y := by
  obtain ⟨⟨_,F,i,_⟩,_⟩ := D
  exact (ForkPos.lt F).trans i

variable (hR : presents (· ≤ 2) false R)
include hR

theorem triple_limit (D : triple R c y) : IsSuccLimit c :=
  strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) (triple_lt D) D.2

theorem portable_triple : Portable R (triple R) := by
  rintro c y D d J
  have p := (triple_limit hR D).bot_lt
  have g := triple_lt D
  obtain ⟨⟨b,F,i,r⟩,w⟩ := D
  exact ⟨⟨_,(J.cut i.le).fork p F,(add_lt_add_iff_left d).2 i,
    (J (p.trans (ForkPos.lt F)) i.le le_rfl).1 r⟩,(J p g.le le_rfl).2 w⟩

theorem triple_branch (D : triple R c y) (V : Repeated R c t) :
    Below R c y ((ω : O)^t) := by
  obtain ⟨⟨b,F,i,r⟩,w⟩ := D
  obtain ⟨Q,T,A⟩ := V
  obtain ⟨z,l,q⟩ := T.ex.lift hR w A b i
  have J := (empty_branch R).grow hR T
  rw [zero_add] at J
  have h := ForkPos.lt F
  have u := T.bound q
  exact ⟨z,l,_,J,⟨b,⟨⟨c,le_rfl,h⟩,ForkPos.rowTwo F⟩,q,
    (laws hR).between r u l.le⟩,
    (laws hR).between (rowOne_of_rowTwo hR w) (h.le.trans u) l.le⟩

theorem triple_closure (D : triple R c y) : ClosedBelow R c (cut R c) := by
  intro δ h
  have L := triple_limit hR D
  have J := (repeated_iff L.bot_lt).2 ((cut_limit R L).add_one_lt h)
  obtain ⟨_,_,F,H,f⟩ := triple_branch hR D J
  exact H.closed hR f δ ((lt_add_one δ).trans_le (right_le_opow _ one_lt_omega0))

theorem triple_cut (D : triple R c y) : ∃ i, Ordinal.gamma i = cut R c := by
  have L := triple_limit hR D
  obtain ⟨s,E⟩ := (triple_closure hR D).range L (cut_limit R L).bot_lt
  apply mem_range_gamma.2
  exact ((veblen_le_veblen_iff_right.2 zero_le).trans_eq E).antisymm
    (isNormal_veblen_zero.strictMono.id_le _)

#print axioms portable_triple
#print axioms triple_branch
#print axioms triple_closure
#print axioms triple_cut

end
end LogicUnity.CrossRepo.WilkenInterval
