import LogicUnity.CrossRepo.WilkenIntervalBootstrap

/-!
# Preservation of the constructed patterns under interval translations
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

/-- Positive rows in (0,y] survive translation by d. -/
def Shift (R : Rows) (d y : O) :=
  ∀ ⦃a b⦄, 0 < a → a ≤ b → b ≤ y →
    (R 1 a b → R 1 (d + a) (d + b)) ∧ (R 2 a b → R 2 (d + a) (d + b))

def Portable (R : Rows) (P : Shape) :=
  ∀ ⦃u y⦄, P u y → ∀ ⦃d⦄, Shift R d y → P (d + u) (d + y)

variable {R : Rows} {k : ℕ} {d u x y v w : O} {P Q : Shape}

theorem Shift.cut (H : Shift R d y) (g : x ≤ y) : Shift R d x :=
  fun _ _ p l b => H p l (b.trans g)

theorem Shift.fork (H : Shift R d y) (p : 0 < x) (F : ForkPos R k x y) :
    ForkPos R k (d+x) (d+y) := by
  induction k generalizing y with
  | zero =>
    exact ⟨(add_lt_add_iff_left _).2 F.1,(H p F.1.le le_rfl).2 F.2⟩
  | succ k ih =>
    obtain ⟨⟨b,f,g⟩,r⟩ := F
    exact ⟨⟨_,ih (H.cut g.le) f,(add_lt_add_iff_left _).2 g⟩,
      (H p ((ForkPos.lt f).trans g).le le_rfl).2 r⟩

theorem portable_flat (R : Rows) : Portable R Flat :=
  fun _ _ h _ _ => (add_le_add_iff_left _).2 h

theorem portable_tick (R : Rows) : Portable R Tick :=
  fun _ _ h _ _ => (add_lt_add_iff_left _).2 h

theorem Portable.join (A : Portable R P) (B : Portable R Q) (S : Tall R w Q) :
    Portable R (joinPat P Q) := by
  rintro u y ⟨z,p,q⟩ d H
  exact ⟨_,A p (H.cut (S.bound q)),B q H⟩

theorem Portable.rise (A : Portable R P) (T : Tall R v P) (k : ℕ) :
    Portable R (rise R k P) := by
  rintro u y ⟨x,g,p,r⟩ d H
  have X := zero_le.trans_lt g
  refine ⟨_,(add_lt_add_iff_left d).2 g,?_,(H X (T.inside_le p) le_rfl).1 r⟩
  cases k with
  | zero => exact A p H
  | succ k =>
    obtain ⟨b,F,q⟩ := p
    exact ⟨_,(H.cut (T.bound q)).fork X F,A q H⟩

theorem Portable.embed (A : Portable R P) (B : Portable R Q)
    (S : Tall R w Q) (k : ℕ) : Portable R (embed R k P Q) := by
  rintro u y ⟨x,g,⟨b,⟨F,p⟩,q⟩,r⟩ d H
  have X := zero_le.trans_lt g
  have J := H.cut (S.bound q)
  exact ⟨_,(add_lt_add_iff_left d).2 g,
    ⟨_,⟨J.fork X F,(A.join (portable_tick R) (tick R)) p J⟩,B q H⟩,
    (H X ((ForkPos.lt F).le.trans (S.bound q)) le_rfl).1 r⟩

/-- A height realized within the wall at its own index, by a fixed
pattern that survives every positive translation of that interval. -/
def Realized (R : Rows) (v : O) :=
  ∃ P, Tall R v P ∧ Portable R P ∧ P 0 (lhVal v)

theorem realize (T : Tall R v P) (B : Portable R P) (p : P 0 y) (g : y ≤ lhVal v) :
    Realized R v := by
  have H := T.join (flat R)
  rw [add_zero] at H
  exact ⟨_,H,B.join (portable_flat R) (flat R),_,p,g⟩

theorem Tall.size (T : Tall R v P) (p : P u y) : v ≤ y := by
  induction v using Ordinal.lt_wf.induction generalizing P y with
  | h v ih =>
    apply le_of_not_gt
    intro h
    obtain ⟨a,l,Q,S,q⟩ := T.pre p h
    exact l.not_ge (ih _ h S q)

#print axioms Shift.fork
#print axioms Portable.rise
#print axioms Portable.embed
#print axioms realize
#print axioms Tall.size

end
end LogicUnity.CrossRepo.WilkenInterval
