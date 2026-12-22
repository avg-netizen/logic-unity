import LogicUnity.CrossRepo.ImageCoreCrossingRetraction

/-!
# Finite witnesses for the bounds furnished by the minimal inverse image map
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

theorem finite_signed_test {R : (Ω → Ω) → Prop}
    (h : ∀ V, SignedLimit a b V → ∀ᶠ f in V.toFilter, R f) :
    ∃ F, ∀ f, Copy a F f → (∀ x ∈ F, f x < b) → R f := by
  by_contra! e
  obtain ⟨V,w⟩ := simultaneous
    (fun F f => Copy a F f ∧ (∀ x ∈ F, f x < b) ∧ ¬R f)
    (fun s k => ⟨copy_mono_subset k.1 s,fun _ i => k.2.1 _ (s i),k.2.2⟩) e
  have v : SignedLimit a b V := fun F => (w F).mono fun _ t => ⟨t.1,t.2.1⟩
  obtain ⟨_,k,_,_,m⟩ := ((h _ v).and (w ∅)).exists
  exact m k

/-- Removing the cap is valid at a split respected by one signed
limit. The limit furnishes a final copy preserving both sides. -/
theorem remove_signed_cap (u : SignedLimit a S U) (q' : pullBound reg U q = q)
    (low : q < S) (R : Ω → Prop)
    (stable : ∀ y z, (y < q ↔ z < q) → R z → R y)
    (h : ∀ V, SignedLimit a S V → ∀ᶠ f in V.toFilter, R (f x)) :
    ∃ F, x ∈ F ∧ ∀ f, Copy a F f → R (f x) := by
  obtain ⟨F,k⟩ := finite_signed_test h
  refine ⟨insert x F,Finset.mem_insert_self ..,fun f w => ?_⟩
  have side : ∀ᶠ g in U.toFilter, f x < q ↔ g (f x) < q := by
    rcases lt_or_ge (f x) q with t|t
    · exact (pullBound_low reg (t.trans_eq q'.symm)).mono fun _ j => iff_of_true t j
    exact (u.pull_high reg (q'.trans_lt low) (q'.le.trans t)).mono fun _ j =>
      iff_of_false t.not_gt j.not_gt
  obtain ⟨g,p,t,l⟩ := (side.and (u (F.image f))).exists
  have i (z) (o : z ∈ F) := Finset.mem_image_of_mem f o
  exact stable _ _ p (k _ ((copy_mono_subset w (Finset.subset_insert ..)).comp i t)
    (fun _ o => l _ (i _ o)))

theorem MinimalSigned.hold (v : MinimalSigned a S U) (q' : pullBound reg U q = q)
    (low : q < S) (m : pullBound reg U x < q) :
    ∃ F, x ∈ F ∧ ∀ f, Copy a F f → f x < q := by
  refine remove_signed_cap reg v.free.1 q' low (· < q) (fun _ _ t => t.mpr) ?_
  intro V w
  have e := v.on_range reg w q'
  exact pullBound_low reg (lt_of_not_ge fun t =>
    m.not_ge (e.ge.trans (pullBound_monotone reg U t)))

theorem MinimalSigned.guard (v : MinimalSigned a S U) (q' : pullBound reg U q = q)
    (low : q < S) (m : q < pullBound reg U x) :
    ∃ F, x ∈ F ∧ ∀ f, Copy a F f → q ≤ f x := by
  refine remove_signed_cap reg v.free.1 q' low (q ≤ ·)
    (fun _ _ e t => le_of_not_gt (fun h => t.not_gt (e.mp h))) ?_
  intro V w
  have e := v.on_range reg w q'
  exact w.pull_high reg (w.pull_lt reg low) (le_of_not_gt fun t =>
    m.not_ge ((pullBound_monotone reg U t.le).trans e.le))

#print axioms finite_signed_test
#print axioms remove_signed_cap
#print axioms MinimalSigned.hold
#print axioms MinimalSigned.guard

end LogicUnity.CrossRepo.ImageCoreCofinalLift
