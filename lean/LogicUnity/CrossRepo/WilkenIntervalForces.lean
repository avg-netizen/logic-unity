import LogicUnity.CrossRepo.WilkenIntervalAttach
import LogicUnity.CrossRepo.WilkenIntervalTriple

/-!
# Forcing an arbitrary normal range by a finite pattern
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

/-- The source of every occurrence has first missing height in
the range of f. The two row requirements permit lifting an earlier
pattern into the occurrence and reflecting it at the source. -/
structure Forces (R : Rows) (f : O → O) (F : Shape) : Prop where
  ex : Ex R F
  edges : ∀ ⦃c b⦄, F c b → (∃ d, c < d ∧ d ≤ b ∧ R 2 c d) ∧ R 1 c b
  value : ∀ ⦃c b⦄, F c b → cut R c ∈ Set.range f

variable {R : Rows} {f : O → O} {F P Q : Shape} {c b v z t : O}

theorem Forces.bound (H : Forces R f F) (p : F c b) : c ≤ b := by
  obtain ⟨_,i,j,_⟩ := (H.edges p).1
  exact i.le.trans j

theorem Forces.at_zero (H : Forces R f F) : Tall R 0 F :=
  certify H.ex (fun _ _ p => H.bound p) (fun _ _ _ _ g => (not_lt_of_ge zero_le g).elim)

theorem Forces.attach (H : Forces R f F) (T : Tall R v P) : Forces R f (attach F P) :=
  ⟨Ex.and H.ex (T.join (tick R)).ex,fun _ _ p => H.edges p.1,fun _ _ p => H.value p.1⟩

theorem Forces.portable (H : Forces R f F) (S : Tall R z Q)
    (A : Portable R F) (B : Portable R Q) : Portable R (action R F Q) :=
  (A.join B S).rise (H.at_zero.join S) 0

theorem Forces.successor (H : Forces R f F) (N : IsNormal f) (p : F c b) (C : 0 < c)
    (A : Repeated R c (f t)) (l : v < f (t+1)) : Repeated R c v := by
  obtain ⟨s,E⟩ := H.value p
  have h := ((repeated_iff C).1 A).trans_eq E.symm
  have J := Order.add_one_le_of_lt (N.strictMono.lt_iff_lt.1 h)
  exact (repeated_iff C).2 (l.trans_le ((N.monotone J).trans_eq E))

theorem normal_split {β : O} (N : IsNormal f) (p : z ≠ 0) (g : β < f (t + (ω : O)^z)) :
    ∃ i < z, ∃ m : ℕ, β < f (t + (ω : O)^i * (m : O)) := by
  let F (a : O) := f (t + a)
  have M : IsNormal F := N.comp (isNormal_add_right t)
  change β < F ((ω : O)^z) at g
  rw [M.apply_of_isSuccLimit (isSuccLimit_opow_left isSuccLimit_omega0 p),
    Ordinal.lt_iSup_iff] at g
  obtain ⟨⟨s,h⟩,A⟩ := g
  obtain ⟨i,l,m,B⟩ := (lt_omega0_opow p).1 h
  exact ⟨i,l,m,A.trans (M.strictMono B)⟩

variable (hR : presents (· ≤ 2) false R)
include hR

theorem triple_forces : Forces R Ordinal.gamma (triple R) :=
  ⟨triple_ex R,fun _ y p => ⟨⟨y,triple_lt p,le_rfl,p.2⟩,rowOne_of_rowTwo hR p.2⟩,
    fun _ _ p => triple_cut hR p⟩

theorem Branch.forces {γ : O} (H : Branch R γ F) (g : 0 < γ) :
    Forces R (veblen γ) F := by
  refine ⟨H.ex,?_,?_⟩
  · intro c b p
    obtain ⟨d,i,j,r,w,_⟩ := H.top p g
    exact ⟨⟨d,i,j,r⟩,w⟩
  · intro c b p
    obtain ⟨d,i,_,r,_⟩ := H.top p g
    have L := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) i r
    exact (H.closed hR p).range L g

#print axioms Forces.attach
#print axioms Forces.successor
#print axioms normal_split
#print axioms triple_forces
#print axioms Branch.forces

end
end LogicUnity.CrossRepo.WilkenInterval
