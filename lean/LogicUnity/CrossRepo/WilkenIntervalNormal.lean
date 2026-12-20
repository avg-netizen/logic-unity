import LogicUnity.CrossRepo.WilkenIntervalForces

/-!
# Evaluating a forced normal function at an arbitrary ordinal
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

variable {R : Rows} {f : O → O} {F P Q : Shape} {z t : O}
variable (hR : presents (· ≤ 2) false R)
include hR

theorem Forces.act (H : Forces R f F) (N : IsNormal f) (T : Tall R z Q) :
    Tall R (f z) (action R F Q) := by
  induction z using Ordinal.lt_wf.induction generalizing Q with
  | h z ih =>
    have Z := H.at_zero.join T
    refine certify (Z.rise_ex 0) (fun _ _ p => (Z.rise_lt p).le) ?_
    rintro u y ⟨c,h,⟨d,w,q⟩,r⟩ β l
    obtain ⟨s,E⟩ := H.value w
    have V : z ≤ s := by
      apply le_of_not_gt
      intro A
      obtain ⟨b,j,P,M,p⟩ := T.pre q A
      have J := ih _ A M
      have X := (laws hR).between r ((H.bound w).trans (M.bound p)) j.le
      have D : Repeated R c (f s) :=
        ⟨_,J,fun _ k => J.ex.reflect hR r k ⟨b,j,c,k,⟨d,w,p⟩,X⟩⟩
      exact ((repeated_iff h.pos).1 D).ne E
    have A := l.trans_le ((N.monotone V).trans_eq E)
    obtain ⟨P,M,B⟩ := (repeated_iff h.pos).2 A
    obtain ⟨b,j,p⟩ := B u h
    exact ⟨b,j.trans_le ((H.bound w).trans (T.bound q)),_,M,p⟩

theorem Forces.bootstrap (H : Forces R f F) (N : IsNormal f)
    (T : Tall R (f t) P) (S : Tall R z Q) :
    Tall R (f (t + (ω : O)^z)) (action R (WilkenInterval.attach F P) Q) := by
  induction z using Ordinal.lt_wf.induction generalizing P Q t with
  | h z ih =>
    have J := (H.attach T).act hR N S
    refine certify J.ex (fun _ _ p => J.bound p) ?_
    rintro u y ⟨c,h,⟨b,⟨w₀,p⟩,q⟩,r⟩ β l
    obtain ⟨⟨d,i,e,X⟩,W⟩ := H.edges w₀
    have L := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) i X
    have C : Repeated R c (f t) := by
      obtain ⟨a,v,g⟩ := p
      exact ⟨_,T.loose,fun _ s => T.loose.ex.reflect hR W s ⟨_,g,c,s.le,v⟩⟩
    have D : Repeated R c β := by
      by_cases E : z = 0
      · rw [E,opow_zero] at l
        exact H.successor N w₀ L.bot_lt C l
      obtain ⟨j,g,m,B⟩ := normal_split N E l
      obtain ⟨a,k,U,V,w⟩ := S.pre q g
      have ca := (H.bound w₀).trans (V.bound w)
      have M (n : ℕ) : Repeated R c (f (t + (ω : O)^j * (n : O))) := by
        induction n with
        | zero => simpa only [Nat.cast_zero,mul_zero,add_zero] using C
        | succ n A =>
          rw [Nat.cast_succ,mul_add_one,← add_assoc]
          obtain ⟨P',T',p'⟩ := lift_into hR A i e X
          have Y := ih _ g T' V
          have Z := (laws hR).between r ca k.le
          exact ⟨_,Y,fun _ s => Y.ex.reflect hR r s ⟨a,k,c,s,⟨b,⟨w₀,p'⟩,w⟩,Z⟩⟩
      exact (M m).weaken B.le
    obtain ⟨U,V,A⟩ := D
    obtain ⟨a,j,o⟩ := A u h
    exact ⟨a,j.trans_le ((H.bound w₀).trans (S.bound q)),_,V,o⟩

#print axioms Forces.act
#print axioms Forces.bootstrap

end
end LogicUnity.CrossRepo.WilkenInterval
