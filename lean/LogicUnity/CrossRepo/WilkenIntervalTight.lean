import LogicUnity.CrossRepo.WilkenIntervalAttach
import LogicUnity.CrossRepo.WilkenIntervalTransfiniteLower

/-!
# The exact native wall at a proper binary Veblen argument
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
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open WilkenBridgeTransfiniteLastExpNativeWalls (power_slot_tail_of_opow_dvd
  terminal_wall_lastExp_lower_of_mu terminal_lh2_exact_of_mu)
open DotWilkenBridgeBelowGamma (last_veblen_level_of_eps_below_gamma)
open HeightThetaGammaZero (veblenShift)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgePowerTerminal (powerTail)
open DotWilkenBridgePowerCopy (power_tail_succ_of_cofinal_copy)
open private dvd_pos_le lhVal_succ_eq from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a γ t : O}
include hR

theorem Terminal.result (D : Terminal R (veblen γ t) γ) (l : t < veblen γ t) :
    let a := veblen γ t
    Realized R a ∧ lhVal a = endSlot a γ γ + lhVal (logend t) := by
  dsimp only
  let a := veblen γ t
  let c := start a γ
  let b := endSlot a γ γ
  have cp : 0 < c := mul_pos D.ap (opow_pos _ omega0_pos)
  obtain ⟨F,H,A,f⟩ := D.branch hR le_rfl
  have R1 := (D.rows hR).2
  have L := D.lower hR l
  rcases (zero_le : 0 ≤ t).eq_or_lt with E|p
  · subst t
    rw [logend_zero,lhVal_zero,add_zero] at L ⊢
    have B := acts hR γ H (flat R)
    have C := (laws hR).between R1 (H.bound f) L
    exact tight_fixed hR D.answer (D.k hR) D.eps B (portable_action H (flat R) A (portable_flat R))
      ⟨_,cp,⟨_,f,le_rfl⟩,C⟩ L
  let s := (lastSplit t).1
  let z := logend t
  have E : t = s + (ω : O)^z := by
    rw [show z = logend t from rfl,opow_logend p.ne']
    exact (lastSplit_spec p.ne').1
  have sa : veblen γ s < a :=
    (veblen_right_strictMono γ) ((lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_eq E.symm)
  obtain ⟨P,T,B,u,i⟩ := (D.earlier _ sa).inside_fixed hR D.answer (D.k hR) D.eps sa ((ω : O)^γ)
  have I : c + lhVal (veblen γ s) < b :=
    ((add_lt_add_iff_left c).2 (i.trans_le (Ordinal.le_mul_left a D.pos))).trans_le le_self_add
  have za := (logend_le_self t).trans_lt l
  obtain ⟨Q,S,Y,q⟩ := D.earlier _ za
  have U := Y q (D.shift_end hR le_rfl za)
  rw [add_zero] at U
  have W := transfinite_bootstrap hR H D.pos T S
  rw [← E] at W
  have C := (laws hR).between R1 ((H.bound f).trans le_self_add) L
  exact tight_fixed hR D.answer (D.k hR) D.eps W (portable_action (H.attach T) S (portable_attach A B) Y)
    ⟨c,cp,⟨b,⟨f,_,u,I⟩,U⟩,C⟩ L

theorem realized_gamma (s : a < Γ₀) : Realized R a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    have G : ∀ z < a, Realized R z := fun _ p => ih _ p (p.trans s)
    by_cases E : IsEps a
    · obtain ⟨γ,_,g,t,rfl,N⟩ := last_veblen_level_of_eps_below_gamma s E
      have l := proper_of_last N
      exact ((terminal_at hR g l s G).result hR l).1
    exact realized_non_eps hR (s.trans RnGammaZero.gamma0_lt_canonicalAnswer) E G

theorem proper_terminal (g : 0 < γ) (l : t < veblen γ t) (s : veblen γ t < Γ₀) :
    Terminal R (veblen γ t) γ :=
  terminal_at hR g l s (fun _ i => realized_gamma hR (i.trans s))

theorem native_proper (g : 0 < γ) (l : t < veblen γ t) (s : veblen γ t < Γ₀) :
    let a := veblen γ t
    muVal R a = (ω : O)^γ ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O)^γ + a * γ ∧
    lhVal a = a * (ω : O)^γ + a * γ + lhVal (lastExp γ) + lhVal (logend t) := by
  have D := proper_terminal hR g l s
  have J := terminal_lh2_exact_of_mu hR D.answer D.eps g D.power (D.pow_lt hR)
  rw [D.k hR] at J
  rw [last_eq]
  exact ⟨D.power,J,(D.result hR l).2⟩

#print axioms Terminal.result
#print axioms realized_gamma
#print axioms proper_terminal
#print axioms native_proper

end
end LogicUnity.CrossRepo.WilkenInterval
