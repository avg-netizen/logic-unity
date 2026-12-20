import LogicUnity.CrossRepo.WilkenBridgeLimitForkOmegaSqGapMu

/-!
# Existential interval predicates with ordinal descent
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

abbrev Shape := O → O → Prop

/-- A fixed existential pattern of height v. A realization supplies
strictly earlier endpoints of every smaller height at the same left
anchor. The earlier pattern can depend on the realization. -/
def Tall (R : Rows) (v : O) (P : Shape) : Prop :=
  Ex R P ∧ (∀ ⦃u y⦄, P u y → u ≤ y) ∧
    ∀ ⦃u y⦄, P u y → ∀ β, β < v → ∃ z < y, ∃ Q : Shape, Tall R β Q ∧ Q u z
termination_by v
decreasing_by assumption

def Often (P : Shape) (x : O) := ∀ u < x, ∃ y < x, P u y

def joinPat (P Q : Shape) : Shape := fun u y => ∃ z, P u z ∧ Q z y

abbrev Flat : Shape := fun u y => u ≤ y
abbrev Tick : Shape := fun u y => u < y

variable {R : Rows} {v w u y : O} {P Q : Shape}

theorem certify (E : Ex R P) (L : ∀ ⦃u y⦄, P u y → u ≤ y)
    (D : ∀ ⦃u y⦄, P u y → ∀ β, β < v → ∃ z < y, ∃ Q : Shape, Tall R β Q ∧ Q u z) :
    Tall R v P := by
  rw [Tall]
  exact ⟨E,L,D⟩

theorem Tall.ex (T : Tall R v P) : Ex R P := by rw [Tall] at T; exact T.1

theorem Tall.bound (T : Tall R v P) (p : P u y) : u ≤ y := by
  rw [Tall] at T
  exact T.2.1 p

theorem Tall.pre (T : Tall R v P) (p : P u y) {β : O} (h : β < v) :
    ∃ z < y, ∃ Q : Shape, Tall R β Q ∧ Q u z := by
  rw [Tall] at T
  exact T.2.2 p _ h

theorem Tall.weaken (T : Tall R v P) (h : w ≤ v) : Tall R w P :=
  certify T.ex (fun _ _ p => T.bound p) (fun _ _ p _ j => T.pre p (j.trans_le h))

theorem flat (R : Rows) : Tall R 0 Flat :=
  certify Ex.le (fun _ _ p => p) (fun _ _ _ _ j => (not_lt_of_ge zero_le j).elim)

theorem tick (R : Rows) : Tall R 1 Tick := by
  refine certify Ex.lt (fun _ _ p => p.le) ?_
  intro a b p β h
  obtain rfl := Order.lt_one_iff.1 h
  exact ⟨a,p,Flat,flat R,le_rfl⟩

theorem Tall.join (T : Tall R v P) (S : Tall R w Q) : Tall R (v + w) (joinPat P Q) := by
  induction w using Ordinal.lt_wf.induction generalizing Q with
  | h w ih =>
    refine certify (T.ex.comp S.ex (fun _ _ q => S.bound q)) ?_ ?_
    · rintro _ _ ⟨z,p,q⟩
      exact (T.bound p).trans (S.bound q)
    rintro a b ⟨z,p,q⟩ β h
    rcases lt_add_cases h with l|⟨s,l,rfl⟩
    · obtain ⟨r,k,W,g,i⟩ := T.pre p l
      exact ⟨_,k.trans_le (S.bound q),_,g,i⟩
    obtain ⟨r,k,W,g,i⟩ := S.pre q l
    exact ⟨_,k,_,ih _ l g,z,p,i⟩

theorem often_flat (x : O) : Often Flat x := fun u h => ⟨u,h,le_rfl⟩

theorem Often.join (p : Often P u) (q : Often Q u) : Often (joinPat P Q) u := by
  intro w h
  obtain ⟨z,k,A⟩ := p w h
  obtain ⟨y,m,B⟩ := q z k
  exact ⟨y,m,z,A,B⟩

theorem Often.plus_one (h : IsSuccLimit u) (p : Often P u) : Often (joinPat P Tick) u :=
  p.join (fun x l => ⟨x+1,h.add_one_lt l,lt_add_one x⟩)

theorem Often.times (T : Tall R v P) (p : Often P u) (m : ℕ) :
    ∃ Q, Tall R (v * (m : O)) Q ∧ Often Q u := by
  induction m with
  | zero => simpa only [Nat.cast_zero,mul_zero] using
      (show ∃ Q, Tall R 0 Q ∧ Often Q u from ⟨_,flat R,often_flat _⟩)
  | succ m ih =>
    obtain ⟨Q,S,q⟩ := ih
    rw [Nat.cast_succ,mul_add_one]
    exact ⟨_,S.join T,q.join p⟩

#print axioms Tall.weaken
#print axioms Tall.join
#print axioms Often.times

end
end LogicUnity.CrossRepo.WilkenInterval
