import LogicUnity.CrossRepo.WilkenIntervalNormal

/-!
# Lifting a forced normal range through the Veblen hierarchy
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

def Before (R : Rows) (f : O → O) (c b γ : O) :=
  ∃ z < b, ∃ G : Shape, Forces R (veblenWith f γ) G ∧ G c z

variable {R : Rows} {f : O → O} {F Q : Shape} {γ δ z c b : O}

theorem Forces.branch_zero (H : Forces R f F) : Branch R 0 F :=
  branch_intro H.ex (fun _ _ p => H.bound p) (fun _ _ _ h => (lt_irrefl _ h).elim)

theorem Forces.lower (H : Forces R (veblenWith f γ) F) (N : IsNormal f) (l : δ ≤ γ) :
    Forces R (veblenWith f δ) F := by
  rcases l.eq_or_lt with rfl|l
  · exact H
  refine ⟨H.ex,H.edges,?_⟩
  intro c b w
  have U := (mem_range_veblenWith N (zero_le.trans_lt l).ne').1 (H.value w)
  exact ⟨_,U _ l⟩

theorem Before.lower (H : Before R f c b γ) (N : IsNormal f) (l : δ ≤ γ) :
    Before R f c b δ := by
  obtain ⟨a,i,G,T,p⟩ := H
  exact ⟨a,i,G,T.lower N l,p⟩

variable (hR : presents (· ≤ 2) false R)
include hR

theorem before_fixed (N : IsNormal f) (i : c < b) (r : R 2 c b)
    (M : Before R f c b δ) : veblenWith f δ (cut R c) = cut R c := by
  have L := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) i r
  obtain ⟨a,l,G,B,w⟩ := M
  have V := isNormal_veblenWith N δ
  refine le_antisymm ?_ (V.strictMono.id_le _)
  rw [V.apply_of_isSuccLimit (cut_limit R L)]
  refine Ordinal.iSup_le fun v => ?_
  obtain ⟨P,T,A⟩ := (repeated_iff L.bot_lt).2 v.2
  obtain ⟨y,k,q⟩ := T.ex.lift hR r A a l
  have J := B.act hR V T
  have R1 := rowOne_of_rowTwo hR r
  have U := (laws hR).between R1 ((B.bound w).trans (T.bound q)) k.le
  exact ((repeated_iff L.bot_lt).1 ⟨_,J,fun _ h =>
    J.ex.reflect hR R1 h ⟨y,k,c,h,⟨a,w,q⟩,U⟩⟩).le

theorem force_level (N : IsNormal f) (p : 0 < γ) (E : Ex R F)
    (D : ∀ ⦃c y⦄, F c y → ∃ b, c < b ∧ b ≤ y ∧ R 2 c b ∧ R 1 c y ∧
      ∀ δ < γ, Before R f c b δ) : Forces R (veblenWith f γ) F := by
  refine ⟨E,?_,?_⟩
  · intro c y w
    obtain ⟨b,i,l,r,U,_⟩ := D w
    exact ⟨⟨b,i,l,r⟩,U⟩
  intro c y w
  obtain ⟨b,i,_,r,_,M⟩ := D w
  exact (mem_range_veblenWith N p.ne').2 fun _ h => before_fixed hR N i r (M _ h)

#print axioms Forces.lower
#print axioms before_fixed
#print axioms force_level

end
end LogicUnity.CrossRepo.WilkenInterval
