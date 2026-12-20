import LogicUnity.CrossRepo.WilkenLocationBranch

/-!
# The repaired cap throughout each nonfixed part of a branch

We reuse the base-change computation in `WilkenBridgeSecondTowerMuExact`
with an arbitrary residue in the theta block.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open RnTernaryVeblen
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgePostDiagonalComparison
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open WilkenBridgeSecondTowerMuExact (IT_add_lt_base secOmegaSucc_lt_svo)
open private dvd_add_of_dvd IT_Omega_mul_omega_add_Omega mod_add_of_omega_dvd limPart_add_of_omega_dvd
  omega_dvd_Omega omega_lt_epsilon omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5200000

theorem finite_post_mu {a : O} (E : IsEps a) (aI : a < oneInf stdΩ)
    (n : ℕ) (argD_eq : argD stdΩ a = postArg n) :
    muBase 1 a = postPower a n := by
  rw [post_power_equation E]
  let L := stdLadder
  let M := baseLadder (.inr E)
  have div : postArg n / Ω = Ω * ω + Ω + (n:O) :=
    Ordinal.mul_div_cancel _ (L.pos 1).ne'
  have hω_dvd : (ω:O) ∣ Ω * ω + Ω :=
    dvd_add_of_dvd (dvd_mul_of_dvd_left omega_dvd_Omega _) omega_dvd_Omega
  have hmd : (Ω * ω + Ω + (n:O)) % ω = (n:O) := by
    rw [mod_add_of_omega_dvd hω_dvd, Ordinal.mod_eq_of_lt (natCast_lt_omega0 n)]
  have hlp : limPart (Ω * ω + Ω + (n:O)) = Ω * ω + Ω := by
    have h1 := limPart_add_of_omega_dvd (η := (n:O)) hω_dvd
    have h0 : limPart (n:O) = 0 := by
      unfold limPart
      rw [Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 n), mul_zero]
    rw [h1, h0, add_zero]
  obtain ⟨j, hj⟩ := IT_Omega_mul_omega_add_Omega E aI
  have iota := iotaT_eq L M aI hj
  have ch : chi (baseΩ a) (a * ω + a) = 1 := by
    rw [chi_add M _ (one_lt_of_eps E).pos.ne']
    exact (baseΩ_zero a) ▸ (chi_Omega0 (Ω := baseΩ a))
  unfold muBase
  rw [baseΩ_one, muOp, argD_eq, div]
  change (ω:O)^(iotaT stdΩ (baseΩ a) (limPart (Ω * ω + Ω + (n:O))) +
    ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (Ω * ω + Ω + (n:O))))) +
    (Ω * ω + Ω + (n:O)) % ω) = _
  rw [hlp, iota, ch, Nat.cast_one, hmd, ← mul_add_one, add_assoc,
    show (1:O) + (n:O) = ((n + 1 : ℕ):O) by exact_mod_cast Nat.add_comm 1 n,
    opow_add, opow_mul, E]

theorem infinite_post_mu {a η : O} (E : IsEps a) (aI : a < oneInf stdΩ)
    (hω : ω ≤ η) (hη : η < a) (argD_eq : argD stdΩ a = postArg η) :
    muBase 1 a = postMixedIndex a η := by
  have form : postMixedIndex a η = a^(ω+1) * (ω:O)^η := by
    rw [postMixedIndex,postMixedExp,cutExp,←add_assoc,opow_add]
    exact congrArg (· * (ω:O)^η) (diagonal_power_eq E)
  rw [form]
  let L := stdLadder
  let M := baseLadder (.inr E)
  have aΩ : a < Ω := aI.trans (oneInf_lt L)
  have div : postArg η / Ω = Ω * ω + Ω + η :=
    Ordinal.mul_div_cancel _ (L.pos 1).ne'
  have hω_dvd : (ω:O) ∣ Ω * ω + Ω :=
    dvd_add_of_dvd (dvd_mul_of_dvd_left omega_dvd_Omega _) omega_dvd_Omega
  have hmd : (Ω * ω + Ω + η) % ω = η % ω := mod_add_of_omega_dvd hω_dvd
  have hlp : limPart (Ω * ω + Ω + η) = Ω * ω + Ω + limPart η := limPart_add_of_omega_dvd hω_dvd
  have hlim_le : limPart η ≤ η := by
    have := limPart_add_mod η
    exact le_self_add.trans this.le
  have hlim_lt : limPart η < a := hlim_le.trans_lt hη
  have hlim_ne : limPart η ≠ 0 := by
    intro h0
    have h1 := limPart_add_mod η
    rw [h0, zero_add] at h1
    have hlt : η < ω := h1 ▸ Ordinal.mod_lt η omega0_ne_zero
    exact hlt.not_ge hω
  have hIT : ∃ n, IT stdΩ (baseΩ a) n (Ω * ω + Ω + limPart η) (a * ω + a + limPart η) := by
    refine IT_add_lt_base (limPart η) ?_ ?_ ?_ (IT_Omega_mul_omega_add_Omega E aI) hlim_lt
    · exact aΩ.le.trans le_add_self
    · intro h; exact (L.pos 1).ne' ((add_eq_zero_iff.1 h).2)
    · intro q hq hq0 hqlim
      have hqa : q ≤ a := (hqlim.trans_lt hlim_lt).le
      have hqΩ : q ≤ Ω := hqa.trans aΩ.le
      have hq_dvd_Ω : q ∣ Ω := principal_dvd_of_le hq hq0 (L.principal 1) (L.pos 1).ne' hqΩ
      have hq_dvd_a : q ∣ a := principal_dvd_of_le hq hq0 (principal_of_eps E) (one_lt_of_eps E).pos.ne' hqa
      exact ⟨dvd_add_of_dvd (dvd_mul_of_dvd_left hq_dvd_Ω _) hq_dvd_Ω,
        dvd_add_of_dvd (dvd_mul_of_dvd_left hq_dvd_a _) hq_dvd_a⟩
  obtain ⟨j, hj⟩ := hIT
  have iota := iotaT_eq L M aI hj
  have ch : chi (baseΩ a) (a * ω + a + limPart η) = 0 := by
    rw [chi_add M _ hlim_ne]
    exact chi_of_lt (by simpa only [baseΩ_zero] using hlim_lt)
  unfold muBase
  rw [baseΩ_one, muOp, argD_eq, div]
  change (ω:O)^(iotaT stdΩ (baseΩ a) (limPart (Ω * ω + Ω + η)) +
    ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (Ω * ω + Ω + η)))) +
    (Ω * ω + Ω + η) % ω) = _
  rw [hlp, iota, ch, Nat.cast_zero, add_zero, hmd, add_assoc, limPart_add_mod η,
    ← mul_add_one, opow_add, opow_mul, E]

def modeExp (δ : O) : O := if δ<ω then δ+1 else δ

def mode (a δ : O) : O := (ω:O)^(diagonalExp a + modeExp δ)

theorem mode_finite (a : O) (n : ℕ) : mode a n = postPower a n := by
  rw [mode,modeExp,if_pos (natCast_lt_omega0 n),postPower,postExp,add_assoc]

theorem mode_infinite (a : O) {δ : O} (W : ω≤δ) : mode a δ = postMixedIndex a δ := by
  rw [mode,modeExp,if_neg W.not_gt,postMixedIndex,postMixedExp,diagonalExp,cutExp,cutExp,add_assoc]

theorem mode_strict (a : O) : StrictMono (mode a) := by
  intro x y h
  apply (isNormal_opow one_lt_omega0).strictMono
  apply (add_lt_add_iff_left _).2
  unfold modeExp
  split
  · next X =>
    split
    · exact (add_one_le_of_lt h).trans_lt (lt_add_one y)
    · next Y => exact (isSuccLimit_omega0.add_one_lt X).trans_le (le_of_not_gt Y)
  · split
    · exact h.trans (lt_add_one y)
    · exact h

theorem repaired_post_branch {δ i : O} (B : postBranch δ i < oneInf stdΩ)
    (D : δ<postBranch δ i) (I : i<postBranch δ i) :
    muBase 1 (postBranch δ i) = mode (postBranch δ i) δ := by
  have J := post_argument (B.trans (oneInf_lt stdLadder)) D I
  rcases lt_or_ge δ ω with W|W
  · obtain ⟨n,rfl⟩ := lt_omega0.1 W
    exact (finite_post_mu (post_eps _ _) B n J).trans (mode_finite _ _).symm
  · exact (infinite_post_mu (post_eps _ _) B W D J).trans (mode_infinite _ W).symm

#print axioms finite_post_mu
#print axioms infinite_post_mu
#print axioms mode_finite
#print axioms mode_infinite
#print axioms mode_strict
#print axioms repaired_post_branch
end
end LogicUnity.CrossRepo.WilkenLocation
