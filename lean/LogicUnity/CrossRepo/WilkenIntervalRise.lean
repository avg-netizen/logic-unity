import LogicUnity.CrossRepo.WilkenIntervalDescent

/-!
# One-row reflection and the finite Veblen constructors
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

/-- A row-one interval, with a fork below its tail at positive levels. -/
def inside (R : Rows) : ℕ → Shape → Shape
  | 0, P => P
  | k+1, P => joinPat (ForkPos R k) P

def rise (R : Rows) (k : ℕ) (P : Shape) : Shape :=
  fun u y => ∃ x, u < x ∧ inside R k P x y ∧ R 1 x y

variable {R : Rows} {k : ℕ} {v u x y z b : O} {P : Shape}

theorem Tall.inside_le (T : Tall R v P) (p : inside R k P x y) : x ≤ y := by
  cases k with
  | zero => exact T.bound p
  | succ k =>
    obtain ⟨_,h,q⟩ := p
    exact (ForkPos.lt h).le.trans (T.bound q)

theorem Tall.inside_ex (T : Tall R v P) (k : ℕ) : Ex R (inside R k P) := by
  cases k with
  | zero => exact T.ex
  | succ k => exact (ForkPos.ex k).comp T.ex (fun _ _ p => T.bound p)

theorem Tall.rise_lt (T : Tall R v P) (p : rise R k P u y) : u < y := by
  obtain ⟨x,h,q,_⟩ := p
  exact h.trans_le (T.inside_le q)

theorem Tall.rise_ex (T : Tall R v P) (k : ℕ) : Ex R (rise R k P) :=
  Ex.lt.comp ((T.inside_ex k).guard (by decide)) (fun _ _ q => T.inside_le q.1)

variable (hR : presents (· ≤ 2) false R)
include hR

theorem Tall.reflect (T : Tall R v P) (r : R 1 x y)
    (l : z < y) (p : inside R k P x z) : Often (rise R k P) x :=
  fun _ h => (T.rise_ex k).reflect hR r h
    ⟨z,l,x,h,p,rowOne_between hR (by decide) (T.inside_le p) l.le r⟩

/-- Every height yields a divisibility bound when witnessed at the
source of a row-one edge. No syntax of ordinal terms is required. -/
theorem Tall.dvd (T : Tall R v P) (r : R 1 x y) (p : P x y) : (ω : O) ^ v ∣ x := by
  induction v using Ordinal.lt_wf.induction generalizing P x y with
  | h v ih =>
    refine opow_dvd_of_forall_lt fun β l => opow_succ_dvd_of_cofinal fun u h => ?_
    obtain ⟨z,g,Q,B,q⟩ := T.pre p l
    obtain ⟨t,k,a,H,m,S⟩ := B.reflect (k:=0) hR r g q u h
    exact ⟨_,H,(B.inside_le m).trans_lt k,ih _ l B S m⟩

theorem Tall.opow (T : Tall R v P) : Tall R ((ω : O) ^ v) (rise R 0 P) := by
  induction v using Ordinal.lt_wf.induction generalizing P with
  | h v ih =>
    refine certify (T.rise_ex 0) (fun _ _ p => (T.rise_lt p).le) ?_
    rintro u y ⟨x,h,p,r⟩ β l
    have A := T.inside_le p
    by_cases e : v = 0
    · rw [e,opow_zero] at l
      obtain rfl := Order.lt_one_iff.1 l
      exact ⟨u,h.trans_le A,_,flat R,le_rfl⟩
    obtain ⟨γ,g,m,b⟩ := (lt_omega0_opow e).1 l
    obtain ⟨z,i,Q,B,q⟩ := T.pre p g
    have f := B.reflect (k:=0) hR r i q
    obtain ⟨D,G,d⟩ := f.times (ih _ g B) m
    obtain ⟨w,s,o⟩ := d u h
    exact ⟨w,s.trans_le A,_,G.weaken b.le,o⟩

theorem Tall.rise_often (T : Tall R v P) (F : ForkPos R k x b)
    (A : Often P x) : Often (rise R k P) x := by
  have B := T.ex.lift hR (ForkPos.rowTwo F) A
  have L := ForkPos.lt F
  have S := rowOne_of_rowTwo hR (ForkPos.rowTwo F)
  cases k with
  | zero =>
    obtain ⟨z,h,q⟩ := B x L
    exact T.reflect hR S h q
  | succ k =>
    obtain ⟨⟨c,f,g⟩,_⟩ := F
    obtain ⟨z,h,q⟩ := B c g
    exact T.reflect hR S h ⟨c,f,q⟩

#print axioms Tall.dvd
#print axioms Tall.opow
#print axioms Tall.rise_often

end
end LogicUnity.CrossRepo.WilkenInterval
