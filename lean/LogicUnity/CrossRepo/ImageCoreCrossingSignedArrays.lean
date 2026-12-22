import LogicUnity.CrossRepo.ImageCoreCrossingSplitError

/-!
# An idempotent gives finite arrays for any relation stable under signed copies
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

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem array_of_idempotent (e : composeCopies U U = U)
    (R : (Ω → Ω) → (Ω → Ω) → Prop)
    (r : ∀ᶠ f in U.toFilter, R id f)
    (keep : ∀ f g, R f g → ∀ᶠ h in U.toFilter, R (h ∘ f) (h ∘ g))
    (n : ℕ) (Q : (Ω → Ω) → Prop) (m : ∀ᶠ f in U.toFilter, Q f) :
    ∃ W : ℕ → Ω → Ω, (∀ i < n, Q (W i)) ∧ ∀ i j, i < j → j < n → R (W i) (W j) := by
  induction n generalizing Q with
  | zero => exact ⟨fun _ => id,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨W,w,k⟩ := ih _ (r.and ((comp_eventually e).mp m))
    have extend (i) (l : i < n) : ∀ᶠ h in U.toFilter,
        Q (h ∘ W i) ∧ R h (h ∘ W i) ∧ ∀ j ∈ Finset.range n, i < j → R (h ∘ W i) (h ∘ W j) := by
      refine (w i l).2.and ((keep _ _ (w i l).1).and ((eventually_all_finset _).mpr ?_))
      intro j u
      by_cases p : i < j
      · exact (keep _ _ (k _ _ p (Finset.mem_range.mp u))).mono fun _ z _ => z
      exact Eventually.of_forall fun _ v => (p v).elim
    obtain ⟨h,a,b⟩ := (m.and ((eventually_all_finset (Finset.range n)).mpr
      fun i z => extend i (Finset.mem_range.mp z))).exists
    let V : ℕ → Ω → Ω
      | 0 => h
      | i+1 => h ∘ W i
    refine ⟨V,?_,?_⟩
    · rintro (_|i) t
      · exact a
      exact (b i (Finset.mem_range.mpr (by omega))).1
    rintro (_|i) (_|j) u t
    · omega
    · exact (b j (Finset.mem_range.mpr (by omega))).2.1
    · omega
    exact (b i (Finset.mem_range.mpr (by omega))).2.2 j (Finset.mem_range.mpr (by omega)) (by omega)

theorem SignedLimit.change_after (v : SignedLimit b S U) (k : Changed c xs l f g) :
    ∀ᶠ h in U.toFilter, Changed c xs l (h ∘ f) (h ∘ g) := by
  let ys := xs.map (spliceAt c f g)
  refine (v ys.toFinset).mono fun h j w => k ?_
  have a := j.1.2.2 ys l (fun _ i => List.mem_toFinset.mpr i)
  have e : h ∘ spliceAt c f g = spliceAt c (h ∘ f) (h ∘ g) := by
    funext x
    simp only [Function.comp_apply,spliceAt]
    split <;> rfl
  change Fact ys l ↔ Fact (List.map h (List.map (spliceAt c f g) xs)) l at a
  rw [List.map_map,e] at a
  exact w.trans a.symm

theorem SignedLimit.preserve_lt (v : SignedLimit b S U) (k : x < y) :
    ∀ᶠ h in U.toFilter, h x < h y :=
  (v {x,y}).mono fun _ j => j.1.1 _ (by simp) _ (by simp) k

#print axioms array_of_idempotent
#print axioms SignedLimit.change_after
#print axioms SignedLimit.preserve_lt

end LogicUnity.CrossRepo.ImageCoreCofinalLift
