import LogicUnity.CrossRepo.ImageCoreCrossingMinimalSigned

/-!
# Inverse images of initial segments under limits of signed copies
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

/-- Least input whose images are eventually at or above q. We
use the stage as the endpoint for an empty upper inverse image. -/
noncomputable def pullBound (U : Ultrafilter (Ω → Ω)) (q : Ω) :=
  wellFounded_lt.min {x | S ≤ x ∨ ∀ᶠ f in U.toFilter, q ≤ f x} ⟨S,Or.inl le_rfl⟩

theorem pullBound_le (U : Ultrafilter (Ω → Ω)) (q : Ω) : pullBound reg U q ≤ S :=
  by
    unfold pullBound
    apply wellFounded_lt.min_le
    exact Or.inl le_rfl

theorem SignedLimit.pull_lt (v : SignedLimit a S U) (t : q < S) :
    pullBound reg U q < S := by
  obtain ⟨x,l,F,_,k⟩ := guarded_below reg t
  have h : ∀ᶠ f in U.toFilter, q ≤ f x := (v F).mono fun _ i =>
    k _ (copy_lower_parameter i.1 (botI_le reg _))
  exact (wellFounded_lt.min_le (s:={x | S ≤ x ∨ ∀ᶠ f in U.toFilter, q ≤ f x})
    (Or.inr h)).trans_lt l

theorem pullBound_in (U : Ultrafilter (Ω → Ω)) (q : Ω) :
    S ≤ pullBound reg U q ∨ ∀ᶠ f in U.toFilter, q ≤ f (pullBound reg U q) :=
  by
    unfold pullBound
    let Z : Set Ω := {x : Ω | S ≤ x ∨ ∀ᶠ (f : Ω → Ω) in U.toFilter, q ≤ f x}
    exact wellFounded_lt.min_mem Z (show Z.Nonempty from ⟨S,Or.inl le_rfl⟩)

theorem pullBound_monotone (U : Ultrafilter (Ω → Ω)) : Monotone (pullBound reg U) := by
  intro p q l
  apply wellFounded_lt.min_le (s:={x | S ≤ x ∨ ∀ᶠ f in U.toFilter, p ≤ f x})
  exact (pullBound_in reg U q).imp id fun k => k.mono fun _ h => l.trans h

theorem pullBound_low (t : x < pullBound reg U q) : ∀ᶠ f in U.toFilter, f x < q := by
  rcases U.em (fun f => q ≤ f x) with r|r
  · exact (t.not_ge (wellFounded_lt.min_le (s:={x | S ≤ x ∨ ∀ᶠ f in U.toFilter, q ≤ f x})
      (Or.inr r))).elim
  exact r.mono fun _ e => lt_of_not_ge e

theorem SignedLimit.pull_high (v : SignedLimit a S U) (l : pullBound reg U q < S)
    (k : pullBound reg U q ≤ x) : ∀ᶠ f in U.toFilter, q ≤ f x := by
  have e := (pullBound_in reg U q).resolve_left l.not_ge
  rcases k.eq_or_lt with rfl|k
  · exact e
  exact (e.and (v {pullBound reg U q,x})).mono fun f h =>
    h.1.trans (h.2.1.1 _ (by simp) _ (by simp) k).le

theorem SignedLimit.pull_test (v : SignedLimit a S U) (xs : x < S) :
    x < pullBound reg U q ↔ ∀ᶠ f in U.toFilter, f x < q := by
  refine ⟨pullBound_low reg,fun t => lt_of_not_ge fun h => ?_⟩
  obtain ⟨f,l,r⟩ := (t.and (v.pull_high reg (h.trans_lt xs) h)).exists
  exact l.not_ge r

theorem SignedLimit.pull_comp (v : SignedLimit a S U) (w : SignedLimit a S V) :
    pullBound reg (composeCopies U V) = pullBound reg U ∘ pullBound reg V := by
  funext q
  let y := pullBound reg (composeCopies U V) q
  let z := pullBound reg U (pullBound reg V q)
  have e (x) (xs : x < S) : x < y ↔ x < z := by
    rw [(v.comp w).pull_test reg xs,v.pull_test reg xs]
    change (∀ᶠ f in U.toFilter, ∀ᶠ g in V.toFilter, g (f x) < q) ↔ _
    exact eventually_congr ((v {x}).mono fun _ i =>
      (w.pull_test reg (i.2 _ (Finset.mem_singleton_self _))).symm)
  apply le_antisymm
  · exact le_of_not_gt fun t => lt_irrefl _ ((e _ (t.trans_le (pullBound_le reg _ _))).mp t)
  exact le_of_not_gt fun t => lt_irrefl _ ((e _ (t.trans_le (pullBound_le reg _ _))).mpr t)

theorem SignedLimit.pull_cut (v : SignedLimit a S U) (c : Cut q) (l : q < S) :
    Cut (pullBound reg U q) := by
  rintro zs n h k ⟨x,i,e⟩ y j
  by_contra! t
  obtain ⟨f,⟨g,_⟩,m,w⟩ := ((v zs.toFinset).and ((pullBound_low reg e).and
    (v.pull_high reg (v.pull_lt reg l) t))).exists
  have z := (g.2.2 zs n (fun _ o => List.mem_toFinset.mpr o)).mp h
  exact w.not_gt (c z (by simpa using k) ⟨_,List.mem_map_of_mem i,m⟩ (f y)
    (by rw [← List.map_dropLast];exact List.mem_map_of_mem j))

#print axioms pullBound_le
#print axioms SignedLimit.pull_lt
#print axioms pullBound_in
#print axioms pullBound_monotone
#print axioms pullBound_low
#print axioms SignedLimit.pull_high
#print axioms SignedLimit.pull_test
#print axioms SignedLimit.pull_comp
#print axioms SignedLimit.pull_cut

end LogicUnity.CrossRepo.ImageCoreCofinalLift
