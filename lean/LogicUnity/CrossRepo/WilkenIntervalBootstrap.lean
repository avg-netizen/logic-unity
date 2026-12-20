import LogicUnity.CrossRepo.WilkenIntervalEmbed

/-!
# Reflection at arbitrary last exponents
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
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open RnVeblenOmega (ForkPos ForkPos.lt ForkPos.rowTwo ForkPos.ex rowOne_refl
  opow_veblen_of_pos isSuccLimit_veblen_of_pos succ_lt_veblen_of_pos
  iterate_veblen_lt veblen_succ_split veblen_add_one_zero_eq_iSup)
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open WilkenBridgeNestedForkGapMu (Ex.and forkPos_at_exact_power_block_explicit forkPos_shift)

set_option maxHeartbeats 750000

abbrev level (k : ℕ) (t : O) := veblen ((k : O) + 1) t

variable {R : Rows} (hR : presents (· ≤ 2) false R)
variable {k : ℕ} {x b e t z : O} {P Q : Shape}
include hR

/-- A pre-pattern for φ(k+1,t) inside the fork and a tail of height z
above it give height φ(k+1,t + ω^z). At a limit, the same shorter tail
can be reused with any reflected pre-pattern. -/
theorem bootstrap (T : Tall R (level k t) P) (S : Tall R z Q) :
    Tall R (level k (t + (ω : O)^z)) (embed R k P Q) := by
  induction z using Ordinal.lt_wf.induction generalizing P Q t with
  | h z ih =>
    refine certify (embed_ex k T S) (fun _ _ p => embed_le S p) ?_
    rintro u y ⟨c,h,⟨b,⟨F,p⟩,q⟩,r⟩ β l
    have C := repeated_inside hR F T p
    have D : Repeated R c β := by
      by_cases E : z = 0
      · rw [E,opow_zero,← Order.succ_eq_add_one] at l
        exact C.succ hR (raises hR k) F l
      obtain ⟨i,g,m,B⟩ := limit_split E l
      obtain ⟨a,j,W,V,w⟩ := S.pre q g
      have ca := (ForkPos.lt F).le.trans (V.bound w)
      have M (n : ℕ) : Repeated R c (level k (t + (ω : O)^i * (n : O))) := by
        induction n with
        | zero => simpa only [Nat.cast_zero,mul_zero,add_zero] using C
        | succ n A =>
          rw [Nat.cast_succ,mul_add_one,← add_assoc]
          obtain ⟨U,L,d⟩ := A.load hR F
          have H := ih _ g L V
          have Y : loaded R k U W c a :=
            ⟨⟨b,⟨F,d⟩,w⟩,rowOne_between hR (by decide) ca j.le r⟩
          exact ⟨_,H,fun _ f => H.ex.reflect hR r f ⟨a,j,c,f,Y⟩⟩
      exact (M m).weaken B.le
    obtain ⟨J,H,A⟩ := D
    obtain ⟨a,i,X⟩ := A u h
    exact ⟨a,i.trans ((ForkPos.lt F).trans_le (S.bound q)),_,H,X⟩

#print axioms bootstrap

end
end LogicUnity.CrossRepo.WilkenInterval
