import LogicUnity.CrossRepo.WilkenIntervalAction

/-!
# Transport and amplification of a prefix within a transfinite branch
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

def attach (F P : Shape) : Shape := fun c b => F c b ∧ joinPat P Tick c b

variable {R : Rows} {F P Q : Shape} {c b v z t γ : O} (H : Branch R γ F)

theorem Branch.attach (H : Branch R γ F) (T : Tall R v P) :
    Branch R γ (attach F P) :=
  branch_intro (Ex.and H.ex (T.join (tick R)).ex) (fun _ _ p => H.bound p.1)
    (fun _ _ p g => H.top p.1 g)

theorem portable_attach (A : Portable R F) (B : Portable R P) : Portable R (attach F P) :=
  fun _ _ p _ J => ⟨A p.1 J,(B.join (portable_tick R) (tick R)) p.2 J⟩

theorem portable_action (H : Branch R γ F) (S : Tall R z Q)
    (A : Portable R F) (B : Portable R Q) : Portable R (action R F Q) :=
  (A.join B S).rise (H.at_zero.join S) 0

variable (hR : presents (· ≤ 2) false R)
include hR

theorem lift_into (D : Repeated R c v) {a : O} (g : c < a) (i : a ≤ b) (r : R 2 c a) :
    ∃ P, Tall R v P ∧ joinPat P Tick c b := by
  obtain ⟨P,T,A⟩ := D
  obtain ⟨z,l,p⟩ := T.ex.lift hR r A c g
  exact ⟨P,T,z,p,l.trans_le i⟩

theorem transfinite_bootstrap (H : Branch R γ F) (gp : 0 < γ)
    (T : Tall R (veblen γ t) P) (S : Tall R z Q) :
    Tall R (veblen γ (t + (ω : O)^z)) (action R (attach F P) Q) := by
  induction z using Ordinal.lt_wf.induction generalizing P Q t with
  | h z ih =>
    have J := acts hR γ (H.attach T) S
    refine certify J.ex (fun _ _ p => J.bound p) ?_
    rintro u y ⟨c,h,⟨b,⟨f,p⟩,q⟩,r⟩ β l
    obtain ⟨d,i,e,X,W,_⟩ := H.top f gp
    have L := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) i X
    have C : Repeated R c (veblen γ t) := by
      obtain ⟨a,v,g⟩ := p
      exact ⟨_,T.loose,fun _ s => T.loose.ex.reflect hR W s ⟨_,g,c,s.le,v⟩⟩
    have D : Repeated R c β := by
      by_cases E : z = 0
      · rw [E,opow_zero] at l
        exact (H.closed hR f).successor L gp C l
      obtain ⟨j,g,m,B⟩ := limit_split E l
      obtain ⟨a,k,U,V,w⟩ := S.pre q g
      have ca := (H.bound f).trans (V.bound w)
      have M (n : ℕ) : Repeated R c (veblen γ (t + (ω : O)^j * (n : O))) := by
        induction n with
        | zero => simpa only [Nat.cast_zero,mul_zero,add_zero] using C
        | succ n A =>
          rw [Nat.cast_succ,mul_add_one,← add_assoc]
          obtain ⟨P',T',p'⟩ := lift_into hR A i e X
          have Y := ih _ g T' V
          have Z := (laws hR).between r ca k.le
          exact ⟨_,Y,fun _ s => Y.ex.reflect hR r s ⟨a,k,c,s,⟨b,⟨f,p'⟩,w⟩,Z⟩⟩
      exact (M m).weaken B.le
    obtain ⟨U,V,A⟩ := D
    obtain ⟨a,j,o⟩ := A u h
    exact ⟨a,j.trans_le ((H.bound f).trans (S.bound q)),_,V,o⟩

#print axioms Branch.attach
#print axioms portable_action
#print axioms transfinite_bootstrap

end
end LogicUnity.CrossRepo.WilkenInterval
