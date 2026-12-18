import LogicUnity.CrossRepo.HeightTowerLocChains
import LogicUnity.CrossRepo.HeightThetaGammaZero

namespace LogicUnity.CrossRepo.DotWilkenHeightRichLocalizations
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Wilken2021 HeightThetaGammaZero HeightTowerLocChains
open RnChainVeblenCube (chainValue veblen_omega_sq_lt_chain2Value)
open Alexander313.Carlson (coreBound)

private abbrev O := Ordinal.{0}
private noncomputable abbrev B : O := veblen ω 0

/-- All the *explicit* finite-coefficient localization chains proposed
in A-R1553 in fact live below the one much smaller bound φ(ω,0). -/
theorem locChain_lt_veblen_omega (d k : ℕ) : locChain d k < B := by
  have BL : Order.IsSuccLimit B := isSuccLimit_of_veblen_fix (veblen_veblen_of_lt Ordinal.omega0_pos 0)
  have step {m : ℕ} {x : O} (xb : x<B)
      (arg : stdΩ 1*(m:O)+x<thetaSup stdΩ 2 1) (xΩ : x<stdΩ 1) :
      thetaLim stdΩ 0 (stdΩ 1*(m:O)+x)<B := by
    have mw : (m:O)<ω := Ordinal.natCast_lt_omega0 _
    have sh := (veblenShift_le_add_one (m:O) x).trans_lt (BL.add_one_lt xb)
    rw [thetaLim_eq stdLadder (by omega) arg,
      theta_std_two_zero_veblen _ (mw.trans omega0_lt_gamma0_local) _ xΩ]
    exact (veblen_lt_veblen_iff_right.2 sh).trans_eq (veblen_veblen_of_lt mw 0)
  induction k with
  | zero =>
    have a := (locChainArg_lt_thetaSup_two_one d 0).1
    have hfix := veblen_veblen_of_lt Ordinal.omega0_pos (0:O)
    have z : (0:O)<B := by
      change 0<veblen ω 0
      rw [←hfix,veblen_zero_apply]
      exact Ordinal.opow_pos _ Ordinal.omega0_pos
    rw [locChain_eq]
    change thetaLim stdΩ 0 (stdΩ 1*((d+1:ℕ):O))<B
    rw [←add_zero (stdΩ 1*((d+1:ℕ):O))]
    exact step z (by simpa [locChainArg] using a) (stdLadder.pos 1)
  | succ k ih =>
    have xx := (locChain_lt_thetaSup_two d k).trans (thetaSup_lt stdLadder (by omega))
    rw [locChain_eq]
    exact step ih (locChainArg_lt_thetaSup_two_one d (k+1)).1 xx

theorem no_three_native_below_veblen_omega {R : Rows} (hR : presents (·≤2) false R)
    {x y z : O} (xB : x<B) (xy:x<y) (yz:y<z) (r:R 2 x y) (s:R 2 y z) : False := by
  have ww : (ω:O)≤(ω:O)^(2:O) := by
    calc (ω:O) = (ω:O)^1 := (opow_one _).symm
         _ ≤ _ := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone one_le_two
  have UB : B≤veblen ((ω:O)^(2:O)) 0 := by
    rcases ww.lt_or_eq with lt|eq
    · exact (veblen_le_veblen_iff_right.2 zero_le).trans_eq (veblen_veblen_of_lt lt 0)
    · exact (congrArg (fun x : O=>veblen x 0) eq).le
  exact xB.not_ge (UB.trans (RnChainVeblenCube.veblen_omega_sq_le_chain2 hR xy yz r s))

theorem locChain_first_two_not_both_native {R : Rows} (hR : presents (·≤2) false R) (d : ℕ) :
    ¬ (R 2 (locChain d 0) (locChain d 1) ∧ R 2 (locChain d 1) (locChain d 2)) := by
  rintro ⟨r,s⟩
  exact no_three_native_below_veblen_omega hR (locChain_lt_veblen_omega d 0)
    (locChain_step_lt d 0) (locChain_step_lt d 1) r s

#print axioms locChain_lt_veblen_omega
#print axioms locChain_first_two_not_both_native
end LogicUnity.CrossRepo.DotWilkenHeightRichLocalizations
