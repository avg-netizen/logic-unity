import LogicUnity.CrossRepo.DotWilkenBridgeRelativeWallAdd
import LogicUnity.CrossRepo.DotWilkenBridgeGridCoordinates

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeRelativeChi
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le)
open RnKappaRecursion NativeMuFirstLevel DotWilkenHeight
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeGridCoordinates
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeArithmetic
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
noncomputable section
set_option maxHeartbeats 1200000

theorem native_relative_wall_ge_index {a y : O} (E : IsEps a)
    (Y : y<nextEps a) : y≤relativeWallIndex a y := by
  have A := addIndec_of_eps E
  obtain ⟨h,b⟩ := has_below_nextEps A (nextEps_spec a) Y
  exact (le_relKappa h).trans (relKappa_le_relLh A.pos b)

private theorem next_inside {a : O} (E : IsEps a) (I : a < infOp 1) :
    nextEps a < (baseΩ a) 1 := by
  have F := successorEps_band_arg (by simpa [infOp_one] using I)
  obtain ⟨_,_,_,_,H⟩ := F
  have P : nextEps a < infOp 1 := by simpa [infOp_one] using H
  have G := infOp_eq_of_mem_Ico (.inl rfl) (.inr E) (one_lt_of_eps E).le I
  exact (G ▸ P : nextEps a < infOp a).trans (oneInf_lt (baseLadder (.inr E)))

/-- Wilken's χ label coincides with the exact successor-grid
status of the genuine relative row-one wall before the next ε. -/
theorem relativeWall_succGrid_iff_chi {a y : O} (E : IsEps a) (I : a < infOp 1)
    (Y : y<nextEps a) :
    SuccGrid a (relativeWallIndex a y) ↔ chi (baseΩ a) y=1 := by
  let L := baseLadder (.inr E)
  have p := (one_lt_of_eps E).pos
  have cI := next_inside E I
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases lt_trichotomy y a with lo|eq|hi
    · rw [relativeWall_lt_base E lo,chi_of_lt (by simpa only [baseΩ_zero] using lo)]
      constructor
      · rintro ⟨j,J⟩
        exact (lo.not_ge (J ▸ Ordinal.le_mul_left _ (zero_le.trans_lt (lt_add_one _)))).elim
      · intro z
        exact (by decide : (0:ℕ)≠1) z |>.elim
    · subst y
      have Z := relativeWall_add_base (x:=0) E (p.trans (lt_nextEps a))
      rw [relativeWall_lt_base E p,zero_add] at Z
      change relativeWallIndex a a=a at Z
      have χ : chi (baseΩ a) a=1 := by
        simpa only [baseΩ_zero] using (chi_Omega0 (Ω:=baseΩ a))
      rw [Z,χ]
      exact ⟨fun _ => rfl,fun _ => ⟨0,by simp⟩⟩
    · by_cases P : IsAddPrincipal y
      · obtain ⟨g,G⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 P.1).resolve_left P.2
        change (ω:O)^g=y at G
        have EA : (ω:O)^a=a := E
        have ag : a<g := (opow_lt_opow_iff_right one_lt_omega0).1
          (EA.trans_lt (hi.trans_eq G.symm))
        have gy : g<y := by
          have hd : g≤y := (right_le_opow _ one_lt_omega0).trans_eq G
          by_contra! Yg
          have Eq := hd.antisymm Yg
          have e : IsEps y := Eq ▸ G
          exact Y.not_ge (nextEps_le_of_lt_eps hi e)
        let b := g-a
        have bp : 0<b := pos_iff_ne_zero.2 (fun e => ag.not_ge (Ordinal.sub_eq_zero_iff_le.1 e))
        have by' : b<y := (Ordinal.sub_le_self _ _).trans_lt gy
        have gEq : a+b=g := Ordinal.add_sub_cancel_of_le ag.le
        have T : a*(ω:O)^b=y := by
          rw [←show (ω:O)^a=a from E,←opow_add,gEq,G]
        have W := relativeWall_principal_grid E (T.trans_lt Y)
        rw [T] at W
        have χ : chi (baseΩ a) y=chi (baseΩ a) b := by
          rw [←G,chi_opow L (by simpa only [baseΩ_zero] using EA) (gy.trans (Y.trans cI)),
            ←gEq,chi_add L a bp.ne']
        rw [W,χ]
        by_cases bA : b<a
        · rw [relativeWall_lt_base E bA,chi_of_lt (by simpa only [baseΩ_zero] using bA)]
          exact ⟨fun P => (not_succGrid_add_small E bp bA P).elim,
            fun h => ((by decide : (0:ℕ)≠1) h).elim⟩
        · have Bc := by'.trans Y
          have rel := (le_of_not_gt bA).trans (native_relative_wall_ge_index E Bc)
          rw [succGrid_add_large E rel]
          exact ih b by' Bc
      · obtain ⟨z,g,F,_⟩ := RnCarlsonRecurrence.exists_add_opow_last y (p.trans hi)
        let b : O := ω^g
        have bp : IsAddPrincipal b := ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
        have by' : b<y := (le_add_self.trans_eq F.symm).lt_of_ne (fun h => P (h ▸ bp))
        have W : relativeWallIndex a y=relativeWallIndex a z+relativeWallIndex a b :=
          F ▸ relativeWall_add E (F ▸ Y)
        have χ : chi (baseΩ a) y=chi (baseΩ a) b :=
          F ▸ chi_add L z bp.2
        rw [W,χ]
        by_cases bA : b<a
        · rw [relativeWall_lt_base E bA,chi_of_lt (by simpa only [baseΩ_zero] using bA)]
          exact ⟨fun h => (not_succGrid_add_small E bp.2.bot_lt bA h).elim,
            fun h => ((by decide : (0:ℕ)≠1) h).elim⟩
        · have Bc := by'.trans Y
          have rel := (le_of_not_gt bA).trans (native_relative_wall_ge_index E Bc)
          rw [succGrid_add_large E rel]
          exact ih b by' Bc

#print axioms native_relative_wall_ge_index
#print axioms relativeWall_succGrid_iff_chi
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeRelativeChi
