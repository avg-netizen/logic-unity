import LogicUnity.CrossRepo.ImageCoreCrossingStage

/-!
# Positive tests and exact pin criteria at a limit of cuts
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

def CutLimit (d : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ t ∈ F, t < d) → ∃ q < d, (∀ t ∈ F, t < q) ∧ Cut q

theorem LossCuts.limit (K0 : LossCuts reg a d) (wd : w < d) : CutLimit d := by
  intro F lo
  let G := insert w F
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have l : G.max' n < d := (Finset.mem_insert.mp (G.max'_mem n)).elim
    (fun e => e.trans_lt wd) (lo _)
  obtain ⟨q,i,j,_,k⟩ := K0 _ l
  exact ⟨q,j,fun _ m => (G.le_max' _ (Finset.mem_insert_of_mem m)).trans_lt i,k⟩

theorem cut_limit_D : CutLimit D :=
  (losses_before reg O).limit reg (botI_lt_leastPosCoreI reg)

namespace CutLimit
variable (H0 : CutLimit d)
include H0

theorem cut : Cut d := by
  rintro zs l k n ⟨x,j,o⟩ y m
  obtain ⟨q,u,i,C⟩ := H0 {x} (by simpa)
  exact (C k n ⟨_,j,i _ (Finset.mem_singleton_self _)⟩ _ m).trans u

include reg

theorem tests (lo : ∀ t ∈ F, t < d) :
    ∃ q < d, (∀ t ∈ F, t < q) ∧ ∀ x y, q ≤ x → x ≤ y → Tests F y x := by
  obtain ⟨q,b,u,C⟩ := H0 _ lo
  exact ⟨q,b,u,fun _ _ i j _ _ h =>
    ⟨h.1,Cut.descend reg C i j (fun _ s => u _ (h.1 _ s)) h.2⟩⟩

theorem eventual : EventuallyBelow d := by
  intro F lo
  obtain ⟨q,i,_,k⟩ := H0.tests reg lo
  exact ⟨q,i,fun _ m t => k _ _ m.le t.le⟩

theorem active : Active d := by
  by_contra u
  obtain ⟨F,k,t⟩ := (inactive_iff reg).mp u
  obtain ⟨q,b,r,i⟩ := H0.tests reg k
  exact t q b r (i q d le_rfl b.le)

theorem no_holes : ¬Holes d xs l := by
  rintro ⟨h,k⟩
  obtain ⟨q,m,u,C⟩ := H0 xs.toFinset (fun _ j => before_last h _ (List.mem_toFinset.mp j))
  obtain ⟨y,i,j,t⟩ := k _ m
  exact t (Cut.descend reg C j.le i.le (fun _ w => u _ (List.mem_toFinset.mpr w)) h)

theorem contact_iff : Contact d ↔ ∀ q < d, ∃ x y, q < x ∧ Fact [x,y,d] 1 := by
  constructor
  · intro h q v
    obtain ⟨x,y,t,m,_⟩ := h {q} (by simpa)
    exact ⟨_,_,m _ (Finset.mem_singleton_self _),t⟩
  intro h F lo
  obtain ⟨q,b,u,k⟩ := H0.tests reg lo
  obtain ⟨x,y,m,t⟩ := h _ b
  obtain ⟨i,j⟩ := triple_shape t
  exact ⟨x,y,t,fun _ e => (u _ e).trans m,fun _ _ w =>
    ⟨k _ _ m.le (i.trans j).le _ _ w,k _ _ (m.trans i).le j.le _ _ w⟩⟩

theorem pin_iff_top (s : Stopped d) (db : d < b) : Pin d b ↔ AtTop d b := by
  refine ⟨Pin.atTop,fun t => (pin_iff reg s db).mpr ?_⟩
  intro F G lo i hi
  obtain ⟨q,b,u,k⟩ := H0.tests reg lo
  obtain ⟨g,j,m,r⟩ := t G i hi _ b
  refine ⟨g,j,m,fun _ h _ o => (u _ h).trans (r _ o),?_⟩
  intro y e
  have v : g y ≤ d := ((hi _ e).2.lt_or_eq).elim
    (fun w => (j.1 _ e _ i w).le.trans_eq m) (fun w => (congrArg g w).le.trans_eq m)
  exact k _ _ (r _ e).le (v.trans (hi _ e).1)
end CutLimit

theorem mark_two_iff_cofinal : Mark reg D 2 ↔ ∀ q < D, ∃ x y, q < x ∧ Fact [x,y,D] 1 :=
  (mark_two_iff_contact reg).trans ((cut_limit_D reg).contact_iff reg)

theorem pin_top_D (db : D < b) : Pin D b ↔ AtTop D b :=
  (cut_limit_D reg).pin_iff_top reg ((least_blocks reg).stopped reg) db

#print axioms cut_limit_D
#print axioms CutLimit.tests
#print axioms CutLimit.active
#print axioms CutLimit.no_holes
#print axioms mark_two_iff_cofinal
#print axioms pin_top_D

end LogicUnity.CrossRepo.ImageCoreCofinalLift
