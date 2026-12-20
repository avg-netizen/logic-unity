import LogicUnity.CrossRepo.WilkenIntervalDivisible

/-!
# Realizing a finite Veblen value at its own wall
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
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgePowerCopy (power_tail_succ_of_cofinal_copy)
open private dvd_pos_le lhVal_succ_eq opow_logend_dvd from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

variable {R : Rows} (hR : presents (· ≤ 2) false R)
variable {n : ℕ} {t a c b s z : O}
include hR

/-- An existential pattern of height a cannot finish strictly
inside the first row-one interval beginning at a. -/
theorem tight {P : Shape} (aΓ : a < Γ₀) (ep : IsEps a)
    (T : Tall R a P) (D : Portable R P) (p : P 0 b) (l : b ≤ lhVal a) :
    Realized R a ∧ lhVal a = b := by
  refine ⟨realize T D p l,(l.eq_or_lt.resolve_right ?_).symm⟩
  intro g
  have B := all_eps_below_gamma0_bridge hR aΓ ep
  have r := (kappaVal_spec hR (aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer)).2.1.1
  rw [B.1.trans B.2.1] at r
  obtain ⟨y,h,q⟩ := T.ex.reflect hR r (admissible_epsilon ep).1.pos ⟨_,g,p⟩
  exact h.not_ge (T.size q)

theorem realize_base (L : level n 0 < Γ₀) (F : ForkPos R n c b) (p : 0 < c)
    (B : b ≤ lhVal (level n 0)) : Realized R (level n 0) ∧ lhVal (level n 0) = b := by
  have T := (flat R).veblen hR (n+1)
  rw [← level_eq] at T
  exact tight hR L (level_eps n 0) T ((portable_flat R).rise (flat R) _) ⟨c,p,⟨b,F,le_rfl⟩,
    rowOne_of_rowTwo hR (ForkPos.rowTwo F)⟩ B

theorem Realized.inside (V : Realized R z) (aΓ : a < Γ₀) (ep : IsEps a)
    (g : z < a) (q : O) :
    ∃ P, Tall R z P ∧ Portable R P ∧ P (a*q) (a*q + lhVal z) ∧ lhVal z < a := by
  obtain ⟨P,T,B,p⟩ := V
  have G := all_eps_below_gamma0_bridge hR aΓ ep
  have l := (lhVal_lt_kappaVal_of_lt hR g (aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer)).trans_eq
    (G.1.trans G.2.1)
  have J := B p (Shift.cell hR ep aΓ q l.le)
  rw [add_zero] at J
  exact ⟨P,T,B,J,l⟩

theorem realize_loaded (aΓ : a < Γ₀) (ep : IsEps a) (m : O) (mp : 0 < m)
    (A : a = level n (s + (ω : O)^z))
    (Y : Realized R (level n s)) (Z : Realized R z) (za : z < a)
    (F : ForkPos R n (a*(ω : O)^m) (a*(ω : O)^m + a*m))
    (L : a*(ω : O)^m + a*m + lhVal z ≤ lhVal a)
    (r : R 1 (a*(ω : O)^m) (lhVal a)) :
    Realized R a ∧ lhVal a = a*(ω : O)^m + a*m + lhVal z := by
  let c := a*(ω : O)^m
  let b := c + a*m
  have cp : 0 < c := mul_pos (admissible_epsilon ep).1.pos (opow_pos _ omega0_pos)
  have sa : level n s < a :=
    (veblen_lt_veblen_iff_right.2 (lt_add_of_pos_right s (opow_pos z omega0_pos))).trans_eq A.symm
  obtain ⟨P,T,B,p,l⟩ := Y.inside hR aΓ ep sa ((ω : O)^m)
  have h : c + lhVal (level n s) < b :=
    (add_lt_add_iff_left c).2 (l.trans_le (Ordinal.le_mul_left _ mp))
  obtain ⟨Q,S,D,q,_⟩ := Z.inside hR aΓ ep za ((ω : O)^m + m)
  rw [mul_add] at q
  have W := bootstrap hR T S
  rw [← A] at W
  exact tight hR aΓ ep W (B.embed D S _) ⟨c,cp,⟨b,⟨F,_,p,h⟩,q⟩,
    (laws hR).between r (le_self_add.trans le_self_add) L⟩ L

theorem Earlier.result (H : Earlier R n t) :
    let m : O := ((n+1:ℕ) : O)
    let a := veblen m t
    Realized R a ∧ lhVal a = a*(ω : O)^m + a*m + lhVal (logend t) := by
  dsimp only
  let m : O := ((n+1:ℕ) : O)
  let a := veblen m t
  have aA := H.small.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have ep : IsEps a := veblen_isEps_nat _ _
  have M : (ω : O)^m ≤ muVal R a := (H.mu hR).ge
  obtain ⟨F,B,_⟩ := forkPos_at_exact_power_block_explicit hR H.small ep n M
  have cp : 0 < a*(ω : O)^m := mul_pos (admissible_epsilon ep).1.pos (opow_pos _ omega0_pos)
  by_cases g : t = 0
  · subst t
    rw [Wilken2021.logend_eq_zero_iff.2 (Or.inl rfl),lhVal_zero,add_zero]
    exact realize_base hR H.small F cp B
  have s := (lastSplit_spec g).1
  rw [← opow_logend g] at s
  have U : a = level n ((lastSplit t).1 + (ω : O)^logend t) := by
    rw [level_eq,← s]
  have l : (lastSplit t).1 < t :=
    (lt_add_of_pos_right _ (opow_pos (logend t) omega0_pos)).trans_eq s.symm
  have Z := (logend_le_self t).trans_lt H.proper
  have V := H.realized _ ((veblen_right_strictMono m) l)
  have mp : 0 < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
  refine realize_loaded hR H.small ep m mp U V (H.realized _ Z) Z F
    (H.lower hR (pos_iff_ne_zero.2 g)) ?_
  obtain ⟨p,i⟩ := admissible_epsilon ep
  have K := all_eps_below_gamma0_bridge hR H.small ep
  have N := nuVal_power_exact_of_small hR aA ep K.2.2.2.1 mp M
  rw [K.1.trans K.2.1] at N
  have J := nuVal_mem_nuSet hR p aA i M
  have D := isLh_rowOne_eq_lhVal_of_dvd_min2 hR p aA i J.1 J.2.1 J.2.2
  rw [N] at D
  exact D.1

theorem Earlier.realize (H : Earlier R n t) : Realized R (veblen ((n+1:ℕ) : O) t) :=
  (H.result hR).1

#print axioms tight
#print axioms Earlier.result
#print axioms realize_base
#print axioms Realized.inside
#print axioms realize_loaded
#print axioms Earlier.realize

end
end LogicUnity.CrossRepo.WilkenInterval
