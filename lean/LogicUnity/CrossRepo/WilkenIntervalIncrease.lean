import LogicUnity.CrossRepo.WilkenIntervalFork

/-!
# Iterating a shorter branch while retaining its source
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

variable {R : Rows} {F Q : Shape} {γ δ c y b z : O}

theorem branch_limit {i : O} (h : i < (ω : O)^z) (p : z ≠ 0) :
    ∃ j < z, ∃ m : ℕ, i < (ω : O)^j * (m : O) :=
  (lt_omega0_opow p).1 h

variable (hR : presents (· ≤ 2) false R)
include hR

/-- A tail of height z carried by the last row-two endpoint
extends the index by ω^z. All reflections here have parameter c. -/
theorem Branch.grow (H : Branch R γ F) (T : Tall R z Q) :
    Branch R (γ + (ω : O)^z) (grow R F Q) := by
  induction z using Ordinal.lt_wf.induction generalizing F Q γ with
  | h z ih =>
    refine branch_intro (grow_ex H T) (fun _ _ p => grow_le H T p) ?_
    rintro c y ⟨⟨b,⟨⟨u,f,l⟩,r⟩,q,s⟩,w⟩ _
    have g := (H.bound f).trans_lt l
    have B : Below R c b γ := ⟨u,l,_,H,f⟩
    refine ⟨b,g,T.bound q,r,w,?_⟩
    intro δ d
    rcases lt_add_cases d with D|⟨i,D,rfl⟩
    · exact B.weaken D.le
    by_cases E : z = 0
    · rw [E,opow_zero] at D
      rw [Order.lt_one_iff.1 D,add_zero]
      exact B
    obtain ⟨j,J,m,M⟩ := branch_limit D E
    obtain ⟨a,t,P,S,p⟩ := T.pre q J
    have V := S.bound p
    have A (n : ℕ) : Below R c b (γ + (ω : O)^j * (n : O)) := by
      induction n with
      | zero => simpa only [Nat.cast_zero,mul_zero,add_zero] using B
      | succ n G =>
        rw [Nat.cast_succ,mul_add_one,← add_assoc]
        obtain ⟨u',k,D,L,d⟩ := G
        have U := ih _ J L S
        have I : WilkenInterval.grow R D P c a :=
          ⟨⟨_,⟨⟨u',d,k⟩,r⟩,p,(laws hR).between s V t.le⟩,
            (laws hR).between w (g.le.trans V) t.le⟩
        obtain ⟨v,L',e⟩ := U.ex.reflect hR s g ⟨_,t,I⟩
        exact ⟨_,L',_,U,e⟩
    exact (A m).weaken ((add_lt_add_iff_left γ).2 M).le

#print axioms Branch.grow

end
end LogicUnity.CrossRepo.WilkenInterval
