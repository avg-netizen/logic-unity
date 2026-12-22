import LogicUnity.CrossRepo.ImageCoreCrossingLinkedReach

/-!
# Continuous enumeration of the fixed points used by the full-width argument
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

/-- We reserve index zero for zero, as for epsEnum. -/
noncomputable def zetaEnum (β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.limitRecOn β 0 (fun _ r => nextZeta r) (fun _ _ f => ⨆ γ : Set.Iio _, f γ.1 γ.2)

theorem zetaEnum_zero : zetaEnum (0 : Ordinal.{u}) = 0 :=
  Ordinal.limitRecOn_zero _ _ _

theorem zetaEnum_add_one (β : Ordinal.{u}) : zetaEnum (β + 1) = nextZeta (zetaEnum β) := by
  rw [zetaEnum, Ordinal.limitRecOn_add_one]
  rfl

theorem zetaEnum_limit {β : Ordinal.{u}} (h : Order.IsSuccLimit β) :
    zetaEnum β = ⨆ γ : Set.Iio β, zetaEnum γ.1 := by
  rw [zetaEnum, Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

theorem zetaEnum_strictMono : StrictMono (zetaEnum : Ordinal.{u} → Ordinal.{u}) := by
  intro α β h
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => exact (not_lt_of_ge bot_le h).elim
  | add_one β ih =>
    rw [zetaEnum_add_one]
    rcases (Order.le_of_lt_succ h).lt_or_eq with hlt | rfl
    · exact (ih hlt).trans (lt_nextZeta _)
    · exact lt_nextZeta _
  | limit β hlim ih =>
    rw [zetaEnum_limit hlim]
    have hsucc : Order.succ α < β := hlim.succ_lt h
    exact (ih (Order.succ α) hsucc (Order.lt_succ α)).trans_le
      (Ordinal.le_iSup (fun γ : Set.Iio β => zetaEnum γ.1) ⟨Order.succ α, hsucc⟩)

theorem zetaEnum_isNormal : Order.IsNormal (zetaEnum : Ordinal.{u} → Ordinal.{u}) :=
  Order.isNormal_iff.mpr ⟨zetaEnum_strictMono, fun β hlim γ hγ => by
    rw [zetaEnum_limit hlim]
    exact Ordinal.iSup_le fun ⟨δ, hδ⟩ => hγ δ hδ⟩


theorem zetaEnum_one : zetaEnum (1 : Ordinal.{u}) = zetaZero := by
  simpa only [zero_add,zetaEnum_zero,nextZeta_zero] using zetaEnum_add_one (0 : Ordinal.{u})

theorem zetaEnum_fp (α : Ordinal.{u}) : epsEnum (zetaEnum α) = zetaEnum α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [zetaEnum_zero,epsEnum_zero]
  | add_one α ih => rw [zetaEnum_add_one,epsEnum_nextZeta]
  | limit α hlim ih =>
    refine le_antisymm ?_ (epsEnum_strictMono.id_le _)
    exact (Order.isNormal_iff.mp (epsEnum_isNormal.comp zetaEnum_isNormal)).2 _ hlim _
      fun γ q => (ih _ q).le.trans (zetaEnum_strictMono q).le

theorem zetaEnum_omega : zetaEnum (ω : Ordinal.{u}) = zetaOmega := by
  have h (n : ℕ) : zetaEnum (n : Ordinal.{u}) = nextZeta^[n] 0 := by
    induction n with
    | zero => simp [zetaEnum_zero]
    | succ n ih => rw [Nat.cast_succ,zetaEnum_add_one,ih,Function.iterate_succ_apply']
  refine le_antisymm ?_ ?_
  · rw [zetaEnum_limit Ordinal.isSuccLimit_omega0]
    refine Ordinal.iSup_le fun ⟨α,t⟩ => ?_
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp t
    exact (h _).le.trans (Ordinal.le_iSup (fun k : ℕ => nextZeta^[k] (0 : Ordinal.{u})) n)
  refine Ordinal.iSup_le fun n => ?_
  rw [← h]
  exact (zetaEnum_strictMono (Ordinal.natCast_lt_omega0 n)).le

theorem FullDepth.closed {φ : Ordinal.{u} → Ordinal.{u}} (s : Order.IsNormal φ)
    (h : Order.IsSuccLimit β) (v : ∀ γ < β, FullDepth reg (φ γ) a) :
    FullDepth reg (φ β) a := by
  intro n
  apply WDepth.of_forall_lt
  intro η e
  obtain ⟨γ,l,t⟩ := (s.lt_iff_exists_lt h).mp e
  exact ⟨φ γ,s.strictMono l,t,v _ l n⟩

#print axioms zetaEnum_zero
#print axioms zetaEnum_add_one
#print axioms zetaEnum_limit
#print axioms zetaEnum_strictMono
#print axioms zetaEnum_isNormal
#print axioms zetaEnum_one
#print axioms zetaEnum_fp
#print axioms zetaEnum_omega
#print axioms FullDepth.closed

end LogicUnity.CrossRepo.ImageCoreCofinalLift
