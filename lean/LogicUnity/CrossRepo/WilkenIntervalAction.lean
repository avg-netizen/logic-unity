import LogicUnity.CrossRepo.WilkenIntervalCut

/-!
# Finite configurations acting at arbitrary Veblen levels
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

def action (R : Rows) (F Q : Shape) := rise R 0 (joinPat F Q)

def Acts (R : Rows) (γ : O) :=
  ∀ ⦃F⦄, Branch R γ F → ∀ ⦃v Q⦄, Tall R v Q →
    Tall R (veblen γ v) (action R F Q)

variable {R : Rows} {γ δ c y v t : O} {F Q : Shape}

theorem Branch.at_zero (H : Branch R γ F) : Tall R 0 F :=
  certify H.ex (fun _ _ p => H.bound p) (fun _ _ _ _ g => (not_lt_of_ge zero_le g).elim)

variable (hR : presents (· ≤ 2) false R)
include hR

theorem Branch.closed_of (H : Branch R γ F) (p : F c y)
    (ih : ∀ δ < γ, Acts R δ) : ClosedBelow R c γ := by
  intro δ h t D
  obtain ⟨b,g,_,r,_,M⟩ := H.top p (zero_le.trans_lt h)
  obtain ⟨a,l,G,B,f⟩ := M _ h
  obtain ⟨P,T,A⟩ := D
  obtain ⟨z,k,q⟩ := T.ex.lift hR r A a l
  have J := ih δ h B T
  have W := rowOne_of_rowTwo hR r
  have w := (laws hR).between W ((B.bound f).trans (T.bound q)) k.le
  exact ⟨_,J,fun u h => J.ex.reflect hR W h ⟨z,k,c,h,⟨a,f,q⟩,w⟩⟩

/-- The first height not realized cofinally at the source must lie
in the range of φ(γ,·). Earlier tail witnesses force its index to
be at least v. This works for successor and limit γ alike. -/
theorem acts (γ : O) : Acts R γ := by
  induction γ using Ordinal.lt_wf.induction with
  | h γ ih =>
    intro F H v
    by_cases e : γ = 0
    · intro Q T
      have A := H.at_zero.join T
      rw [zero_add] at A
      rw [e,veblen_zero_apply]
      exact A.opow hR
    have g := pos_iff_ne_zero.2 e
    induction v using Ordinal.lt_wf.induction with
    | h v inner =>
      intro Q T
      have Z := H.at_zero.join T
      refine certify (Z.rise_ex 0) (fun _ _ p => (Z.rise_lt p).le) ?_
      rintro u y ⟨c,h,⟨d,f,q⟩,r⟩ β l
      obtain ⟨b,i,_,B,_,_⟩ := H.top f g
      have L := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) i B
      obtain ⟨s,E⟩ := (H.closed_of hR f ih).range L g
      have V : v ≤ s := by
        apply le_of_not_gt
        intro A
        obtain ⟨z,j,P,M,p⟩ := T.pre q A
        have J := inner _ A M
        have w := (laws hR).between r ((H.bound f).trans (M.bound p)) j.le
        have D : Repeated R c (veblen γ s) :=
          ⟨_,J,fun w' k => J.ex.reflect hR r k ⟨z,j,c,k,⟨d,f,p⟩,w⟩⟩
        exact ((repeated_iff L.bot_lt).1 D).ne E
      have A := l.trans_le ((veblen_le_veblen_iff_right.2 V).trans_eq E)
      obtain ⟨P,M,B⟩ := (repeated_iff L.bot_lt).2 A
      obtain ⟨z,j,p⟩ := B u h
      exact ⟨z,j.trans_le ((H.bound f).trans (T.bound q)),_,M,p⟩

theorem Branch.closed (H : Branch R γ F) (p : F c y) : ClosedBelow R c γ :=
  H.closed_of hR p (fun _ _ => acts hR _)

#print axioms Branch.closed_of
#print axioms acts
#print axioms Branch.closed

end
end LogicUnity.CrossRepo.WilkenInterval
