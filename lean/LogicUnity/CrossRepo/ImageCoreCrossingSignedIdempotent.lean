import LogicUnity.CrossRepo.ImageCoreCrossingDrift
import Mathlib.Combinatorics.Hindman

/-!
# Idempotent signed copies moving every coordinate with no finite rigidity witness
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

open Filter
variable {U V : Ultrafilter (Ω → Ω)}

theorem FreeSignedLimit.comp (v : FreeSignedLimit a b U) (w : SignedLimit a b V) :
    FreeSignedLimit a b (composeCopies U V) :=
  ⟨v.1.comp w,fun _ n => (v.2 _ n).comp w⟩

theorem freeSignedLimit_closed (a b : Ω) :
    IsClosed {U : Ultrafilter (Ω → Ω) | FreeSignedLimit a b U} := by
  have h : {U : Ultrafilter (Ω → Ω) | FreeSignedLimit a b U} =
      (⋂ F : Finset Ω, {U | ∀ᶠ f in U.toFilter, Copy a F f ∧ ∀ x ∈ F, f x < b}) ∩
      (⋂ x, ⋂ (_ : ¬RigidOver a x), ⋂ y, {U | ∀ᶠ f in U.toFilter, f x ≠ y}) := by
    ext
    simp only [Set.mem_setOf,Set.mem_inter_iff,Set.mem_iInter,FreeSignedLimit,SignedLimit,Drifts]
  rw [h]
  exact IsClosed.inter (isClosed_iInter fun _ => ultrafilter_isClosed_basic _)
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ultrafilter_isClosed_basic _)

theorem signedIdempotent_iff : Covers a b ↔
    ∃ U, FreeSignedLimit a b U ∧ composeCopies U U = U := by
  refine ⟨?_,fun ⟨_,v,_⟩ => freeSignedLimit_iff.mpr ⟨_,v⟩⟩
  intro s
  letI : Semigroup (Ω → Ω) := { mul := fun f g => g ∘ f, mul_assoc := fun _ _ _ => rfl }
  letI : Semigroup (Ultrafilter (Ω → Ω)) := Ultrafilter.semigroup
  have e (U V : Ultrafilter (Ω → Ω)) : U * V = composeCopies U V := by
    exact Ultrafilter.coe_inj.mp (Filter.ext' fun _ => Iff.rfl)
  obtain ⟨u,h⟩ := freeSignedLimit_iff.mp s
  obtain ⟨U,v,t⟩ := exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left
    {U | FreeSignedLimit a b U} ⟨u,h⟩ (freeSignedLimit_closed a b).isCompact
    (fun x i y j => (e x y).symm ▸ FreeSignedLimit.comp i (show FreeSignedLimit a b y from j).1)
  exact ⟨_,v,(e _ _).symm.trans t⟩

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem comp_eventually {p : (Ω → Ω) → Prop} (t : composeCopies U U = U) :
    (∀ᶠ f in U.toFilter, p f) ↔ ∀ᶠ f in U.toFilter, ∀ᶠ g in U.toFilter, p (g ∘ f) :=
  show (∀ᶠ f in U.toFilter, p f) ↔ ∀ᶠ f in (composeCopies U U).toFilter, p f by rw [t]

theorem SignedLimit.idempotent_fixed (v : SignedLimit a b U) (t : composeCopies U U = U)
    (e : SendsTo U x y) : x = y := by
  obtain ⟨f,m,j⟩ := (Filter.Eventually.and e ((comp_eventually (p:=fun f => f x = y) t).mp e)).exists
  exact v.inj e (by simpa only [SendsTo,Function.comp_apply,m] using j)

#print axioms FreeSignedLimit.comp
#print axioms freeSignedLimit_closed
#print axioms signedIdempotent_iff
#print axioms comp_eventually
#print axioms SignedLimit.idempotent_fixed

end LogicUnity.CrossRepo.ImageCoreCofinalLift
