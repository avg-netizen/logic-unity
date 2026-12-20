import LogicUnity.CrossRepo.WilkenIntervalCantor

/-!
# Testing a high native power against a single earlier realization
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
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local)
open WilkenBridgeFiniteVeblenNativeWalls (GapMuBound)
open private veblen_isEps_nat opow_nat_lt_veblen from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a v t : O} {k : ℕ}

theorem level_eq (k : ℕ) (t : O) : level k t = veblen ((k+1:ℕ) : O) t := by
  rw [Nat.cast_succ]

theorem level_eps (k : ℕ) (t : O) : IsEps (level k t) := by
  rw [level_eq]
  exact veblen_isEps_nat k t

theorem height_inside (k : ℕ) (t : O) : (ω : O)^((k+1:ℕ) : O) < level k t := by
  rw [level_eq]
  exact opow_nat_lt_veblen k t

theorem Repeated.below {c : O} (D : Repeated R c v) (p : 0 < c) : v < c := by
  obtain ⟨P,T,A⟩ := D
  obtain ⟨y,l,q⟩ := A 0 p
  exact (T.size q).trans_lt l

include hR

theorem Realized.cells (V : Realized R v) (aΓ : a < Γ₀)
    (ep : IsEps a) (g : v < a) {d : O} (L : IsSuccLimit d) : Repeated R (a*d) v := by
  obtain ⟨P,T,B,p⟩ := V
  have ap := (admissible_epsilon ep).1.pos
  have H := all_eps_below_gamma0_bridge hR aΓ ep
  have la := (lhVal_lt_kappaVal_of_lt hR g (aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer)).trans_eq
    (H.1.trans H.2.1)
  refine ⟨_,T.loose,?_⟩
  intro u h
  let q := u / a + 1
  have uq : u < a * q := (Ordinal.lt_mul_iff_div_lt ap.ne').2 (lt_add_one _)
  have qd : q < d := L.add_one_lt ((Ordinal.lt_mul_iff_div_lt ap.ne').1 h)
  have X := B p (Shift.cell hR ep aΓ q la.le)
  rw [add_zero] at X
  have E : a*q + lhVal v < a*(q+1) := by
    rw [mul_add_one a q]
    exact (add_lt_add_iff_left _).2 la
  exact ⟨_,E.trans ((isNormal_mul_right ap).strictMono (L.add_one_lt qd)),_,uq.le,X⟩

theorem Realized.test (V : Realized R v) (aΓ : a < Γ₀) (ep : IsEps a)
    (g : v < a) (k : ℕ) (m : (ω : O)^((k+1:ℕ) : O) ≤ muVal R a) :
    veblen (k : O) v < a := by
  have L : IsSuccLimit ((ω : O)^((k+1:ℕ) : O)) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (by exact_mod_cast (Nat.succ_pos k).ne')
  obtain ⟨F,_,r⟩ := forkPos_at_exact_power_block_explicit hR aΓ ep k m
  obtain ⟨P,T,B⟩ := V.cells hR aΓ ep g L
  have J := T.veblen hR k
  have Q := T.rise_often hR F B
  have p := (admissible_epsilon ep).1.pos
  obtain ⟨y,l,q⟩ := J.ex.reflect hR r p (Q 0 (mul_pos p L.bot_lt))
  exact (J.size q).trans_lt l

/-- A single earlier realization at t excludes an excessive power
whenever t is strictly below its value at this level. -/
theorem Realized.mu (V : Realized R t) (aΓ : level k t < Γ₀)
    (g : t < level k t) : muVal R (level k t) = (ω : O)^((k+1:ℕ) : O) := by
  have ep := level_eps k t
  have aA := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have G : (ω : O)^((k+1:ℕ) : O) ≤ muVal R (level k t) := by
    rw [level_eq] at aA ⊢
    exact native_mu_ge_veblen_below_A hR _ (by exact_mod_cast Nat.succ_pos k) t aA
  apply le_antisymm _ G
  obtain ⟨η,_,H⟩ := muVal_exists_opow hR aA ep
  rw [H]
  apply opow_le_opow_right omega0_pos
  apply le_of_not_gt
  intro h
  have U : (ω : O)^((k+1+1:ℕ) : O) ≤ muVal R (level k t) := by
    rw [H,Nat.cast_succ]
    exact opow_le_opow_right omega0_pos (Order.add_one_le_of_lt h)
  exact (V.test hR aΓ ep g _ U).ne (level_eq k t).symm

#print axioms Realized.cells
#print axioms Realized.test
#print axioms Realized.mu

end
end LogicUnity.CrossRepo.WilkenInterval
