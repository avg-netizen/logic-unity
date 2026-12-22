import LogicUnity.CrossRepo.ImageCoreCrossingForcedAge

/-!
# Simultaneous finite widths and the next fixed point of the epsilon enumeration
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

/-- The least positive fixed point of the epsilon enumeration above α. -/
noncomputable def nextZeta (α : Ordinal.{u}) :=
  ⨆ j : ℕ, epsEnum^[j] (α + 1)

theorem nextZeta_zero : nextZeta (0 : Ordinal.{u}) = zetaZero := by
  simp only [nextZeta,zero_add,zetaZero]

theorem nextZeta_lt_iff : γ < nextZeta α ↔ ∃ j : ℕ, γ < epsEnum^[j] (α+1) :=
  Ordinal.lt_iSup_iff

theorem lt_nextZeta (α : Ordinal.{u}) : α < nextZeta α :=
  nextZeta_lt_iff.mpr ⟨0, Order.lt_succ α⟩

theorem nextZeta_le (v : α < β) (e : epsEnum β ≤ β) : nextZeta α ≤ β := by
  refine Ordinal.iSup_le fun j => ?_
  induction j with
  | zero => exact Order.succ_le_of_lt v
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (epsEnum_strictMono.monotone ih).trans e

theorem epsEnum_nextZeta (α : Ordinal.{u}) : epsEnum (nextZeta α) = nextZeta α := by
  refine le_antisymm ?_ (epsEnum_strictMono.id_le _)
  have lim : Order.IsSuccLimit (nextZeta α) := by
    refine Ordinal.isSuccLimit_iff.mpr ⟨(bot_le.trans_lt (lt_nextZeta α)).ne',?_⟩
    intro γ h
    obtain ⟨j,hj⟩ := nextZeta_lt_iff.mp h.1
    have s : α+1 < epsEnum (α+1) := by
      rw [epsEnum_add_one]
      have m := (epsEnum_strictMono.id_le α).trans_lt (lt_nextEps (epsEnum α))
      exact (Order.succ_le_of_lt m).lt_of_ne (fun t =>
        (isSuccLimit_nextEps _).2 _ (t ▸ Order.covBy_succ α))
    have u := (epsEnum_strictMono.iterate j) s
    rw [← Function.iterate_succ_apply] at u
    exact h.2 hj (u.trans_le (Ordinal.le_iSup (fun k : ℕ => epsEnum^[k] (α+1)) (j+1)))
  rw [epsEnum_isNormal.apply_of_isSuccLimit lim]
  refine Ordinal.iSup_le fun ⟨γ,v⟩ => ?_
  obtain ⟨j,u⟩ := nextZeta_lt_iff.mp v
  apply le_of_lt
  apply nextZeta_lt_iff.mpr
  exact ⟨j+1,by rw [Function.iterate_succ_apply'];exact epsEnum_strictMono u⟩

/-- Depth at every natural width. -/
def FullDepth (α : Ordinal.{u}) (a : Ω) := ∀ n, WDepth reg n α a

/-- One finite diagram enforces all the widths. -/
def FullForces (α : Ordinal.{u}) (a : Ω) (H : Finset Ω) :=
  a ∈ H ∧ ∀ f, PosCopy O H f → FullDepth reg α (f a)

theorem FullForces.forces (k : FullForces reg α a H) : ImageCoreOrdinal.Forces reg α a H :=
  (wforces_zero_iff reg _ _ _).mp ⟨k.1,fun _ w => k.2 _ w 0⟩

theorem FullForces.zero (a : Ω) : FullForces reg 0 a {a} :=
  ⟨Finset.mem_singleton_self a,fun _ _ n => WDepth.zero reg n _⟩

theorem FullDepth.sup {u : ℕ → Ordinal.{u}} (v : ∀ j, FullDepth reg (u j) a) :
    FullDepth reg (⨆ j, u j) a := by
  intro n
  rw [wdepth_iff]
  intro β e
  obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.mp e
  exact (wdepth_iff reg).mp (v j n) _ hj

theorem FullDepth.next (v : FullDepth reg (α+1) a) : FullDepth reg (nextZeta α) a := by
  refine FullDepth.sup reg fun j => ?_
  induction j with
  | zero => exact v
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact fun n => WDepth.lower_eps reg _ _ _ (ih (n+1))

theorem FullForces.step (k : FullForces reg α a H) (v : Wide reg a b)
    (l : ∀ x ∈ H, x < b) : FullDepth reg (nextZeta α) a :=
  FullDepth.next reg fun n =>
    ImageCoreOrdinal.Width.step_wdepth reg (v (n+1)) ⟨k.1,fun _ w => k.2 _ w n⟩ l

#print axioms nextZeta_zero
#print axioms nextZeta_lt_iff
#print axioms lt_nextZeta
#print axioms nextZeta_le
#print axioms epsEnum_nextZeta
#print axioms FullForces.forces
#print axioms FullForces.zero
#print axioms FullDepth.sup
#print axioms FullDepth.next
#print axioms FullForces.step

end LogicUnity.CrossRepo.ImageCoreCofinalLift
