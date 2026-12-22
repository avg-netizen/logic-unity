import LogicUnity.CrossRepo.ImageCoreCrossingHullDepth
import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Calibration at the third Veblen function
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
open ImageCoreOrdinal
open Ordinal
open scoped Ordinal
variable {α β γ : Ordinal.{u}}

/-- A strictly increasing list of fixed points is at least as
large as the derivative, point by point. -/
theorem veblen_lower {φ : Ordinal.{u} → Ordinal.{u}} (m : StrictMono φ)
    (k : ∀ x, veblen α (φ x) = φ x) (x : Ordinal.{u}) :
    veblen (α+1) x ≤ φ x := by
  have s (y) : φ y ∈ Set.range (veblen (α+1)) := by
    rw [veblen_add_one,mem_range_deriv (isNormal_veblen _)]
    exact k _
  choose g e using s
  have j : StrictMono g := by
    intro y z l
    exact (veblen_lt_veblen_iff_right (o:=α+1)).mp (by rw [e,e];exact m l)
  exact (veblen_le_veblen_iff_right.mpr (j.id_le x)).trans_eq (e x)

theorem veblen_one_le_epsEnum (α : Ordinal.{u}) : veblen 1 α ≤ epsEnum (1+α) := by
  have m : StrictMono (fun x => epsEnum (1+x) : Ordinal.{u} → Ordinal.{u}) :=
    epsEnum_strictMono.comp (Ordinal.isNormal_add_right 1).strictMono
  have e (x : Ordinal.{u}) : veblen 0 (epsEnum (1+x)) = epsEnum (1+x) := by
    rw [veblen_zero_apply]
    exact opow_epsEnum_of_pos (zero_lt_one.trans_le le_self_add)
  simpa using veblen_lower m e α

theorem one_add_of_opow (l : 0 < α) (e : (ω : Ordinal.{u}) ^ α = α) :
    1 + α = α := by
  rw [add_eq_right_iff_mul_omega0_le,one_mul]
  exact (Ordinal.left_le_opow ω l).trans_eq e

theorem veblen_two_le_zetaEnum (α : Ordinal.{u}) : veblen 2 α ≤ zetaEnum (1+α) := by
  have m : StrictMono (fun x => zetaEnum (1+x) : Ordinal.{u} → Ordinal.{u}) :=
    zetaEnum_strictMono.comp (Ordinal.isNormal_add_right 1).strictMono
  have e (x : Ordinal.{u}) : veblen 1 (zetaEnum (1+x)) = zetaEnum (1+x) := by
    have p : 0 < 1+x := zero_lt_one.trans_le le_self_add
    have q := one_add_of_opow (p.trans_le (zetaEnum_strictMono.id_le _))
      (zetaEnum_opow_of_pos p)
    apply le_antisymm _ (right_le_veblen _ _)
    simpa only [q,zetaEnum_fp] using veblen_one_le_epsEnum (zetaEnum (1+x))
  simpa only [one_add_one_eq_two] using veblen_lower m e α

theorem veblen_three_le : veblen 3 (0 : Ordinal.{u}) ≤ nfp zetaEnum 1 := by
  have p : (0 : Ordinal.{u}) < nfp zetaEnum 1 := zero_lt_one.trans_le (Ordinal.le_nfp _ _)
  have j := Ordinal.nfp_fp zetaEnum_isNormal (1 : Ordinal.{u})
  have e := zetaEnum_opow_of_pos p
  rw [j] at e
  have l := veblen_two_le_zetaEnum (nfp zetaEnum (1 : Ordinal.{u}))
  rw [one_add_of_opow p e,j] at l
  change veblen (2+1) 0 ≤ _
  rw [veblen_add_one,deriv_zero_right]
  exact Ordinal.nfp_le_fp (isNormal_veblen _).strictMono.monotone bot_le l

theorem highForce_below_three (l : α < veblen 3 0) : HighForce reg α := by
  obtain ⟨n,t⟩ := Ordinal.lt_nfp_iff.mp (l.trans_le veblen_three_le)
  intro p c
  obtain ⟨x,H,i,w⟩ := highForce_iterate reg n _ c
  rw [Function.iterate_succ_apply'] at w
  exact ⟨x,H,i,w.mono reg (t.le.trans (zetaEnum_strictMono.id_le _))⟩

#print axioms veblen_lower
#print axioms veblen_one_le_epsEnum
#print axioms one_add_of_opow
#print axioms veblen_two_le_zetaEnum
#print axioms veblen_three_le
#print axioms highForce_below_three

end LogicUnity.CrossRepo.ImageCoreCofinalLift
