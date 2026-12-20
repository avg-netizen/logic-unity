import LogicUnity.CrossRepo.WilkenIntervalVeblen

/-!
# A pattern inside the fork and a second above its end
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

/-- The inner pattern need not be left-monotone. We explicitly
existentially bind its left endpoint before reflecting it. -/
def loose (P : Shape) : Shape := joinPat Flat P

def loaded (R : Rows) (k : ℕ) (P Q : Shape) : Shape :=
  fun x y => (∃ b, (ForkPos R k x b ∧ joinPat P Tick x b) ∧ Q b y) ∧ R 1 x y

def embed (R : Rows) (k : ℕ) (P Q : Shape) : Shape :=
  joinPat Tick (loaded R k P Q)

variable {R : Rows} {k : ℕ} {x b y v w t z : O} {P Q : Shape}

theorem Tall.loose (T : Tall R v P) : Tall R v (loose P) := by
  simpa only [zero_add,WilkenInterval.loose] using (flat R).join T

theorem loaded_le (S : Tall R w Q) (p : loaded R k P Q x y) : x ≤ y := by
  obtain ⟨⟨_,⟨F,_⟩,q⟩,_⟩ := p
  exact (ForkPos.lt F).le.trans (S.bound q)

theorem embed_le (S : Tall R w Q) (p : embed R k P Q x y) : x ≤ y := by
  obtain ⟨_,h,r⟩ := p
  exact h.le.trans (loaded_le S r)

theorem embed_ex (k : ℕ) (T : Tall R v P) (S : Tall R w Q) :
    Ex R (embed R k P Q) :=
  Ex.lt.comp (((Ex.and (ForkPos.ex k) (T.join (tick R)).ex).comp S.ex
    (fun _ _ q => S.bound q)).guard (by decide)) (fun _ _ r => loaded_le S r)

theorem limit_split {α β : O} (p : z ≠ 0) (g : β < veblen α (t + (ω : O)^z)) :
    ∃ i < z, ∃ m : ℕ, β < veblen α (t + (ω : O)^i * (m : O)) := by
  let f (a : O) := veblen α (t + a)
  have N : IsNormal f := (isNormal_veblen α).comp (isNormal_add_right t)
  change β < f ((ω : O)^z) at g
  rw [N.apply_of_isSuccLimit (isSuccLimit_opow_left isSuccLimit_omega0 p),
    Ordinal.lt_iSup_iff] at g
  obtain ⟨⟨s,h⟩,M⟩ := g
  obtain ⟨i,l,m,H⟩ := (lt_omega0_opow p).1 h
  exact ⟨i,l,m,M.trans (N.strictMono H)⟩

variable (hR : presents (· ≤ 2) false R)
include hR

theorem repeated_inside (F : ForkPos R k x b) (T : Tall R v P)
    (p : joinPat P Tick x b) : Repeated R x v := by
  obtain ⟨z,q,i⟩ := p
  have A := rowOne_of_rowTwo hR (ForkPos.rowTwo F)
  exact ⟨_,T.loose, fun _ h => T.loose.ex.reflect hR A h ⟨_,i,x,h.le,q⟩⟩

theorem Repeated.load (D : Repeated R x v) (F : ForkPos R k x b) :
    ∃ P, Tall R v P ∧ joinPat P Tick x b := by
  obtain ⟨P,T,A⟩ := D
  obtain ⟨z,i,p⟩ := T.ex.lift hR (ForkPos.rowTwo F) A x (ForkPos.lt F)
  exact ⟨P,T,z,p,i⟩

#print axioms embed_ex
#print axioms limit_split
#print axioms repeated_inside
#print axioms Repeated.load

end
end LogicUnity.CrossRepo.WilkenInterval
