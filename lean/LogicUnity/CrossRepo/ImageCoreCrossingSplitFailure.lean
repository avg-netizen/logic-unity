import LogicUnity.CrossRepo.ImageCoreCrossingMatrixGap
import LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds

/-!
# At any first parameter failure, isolate the moved interval and the upper support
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

open Filter ImageCoreSignedRestart ImageCoreLeastFailParamBounds
variable {U : Ultrafilter (Ω → Ω)}

def DeniedStep (a b : Ω) (F : Finset Ω) : Prop :=
  b ∈ F ∧ (∀ z ∈ F, a ≤ z) ∧
    ∀ f, Copy (stepUp reg b) F f → (∀ z ∈ F, f z < S) → False

theorem DeniedStep.denies (v : DeniedStep reg a b F) : ¬Covers (stepUp reg b) S := by
  intro c
  obtain ⟨_,h,l⟩ := c F
  exact v.2.2 _ h l

theorem LastCut.denied_iff (s : LastCut a S) (h : a ≤ b) :
    ¬Covers (stepUp reg b) S ↔ ∃ F, DeniedStep reg a b F := by
  refine ⟨fun n => ?_,fun ⟨_,v⟩ => v.denies reg⟩
  by_contra! k
  apply n
  intro H
  let L := H.filter (· < a)
  let R := insert b (H.filter (a ≤ ·))
  have lo (x) (i : x ∈ L) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ R) : a ≤ x := (Finset.mem_insert.mp i).elim
    (fun e => h.trans_eq e.symm) (fun j => (Finset.mem_filter.mp j).2)
  have bad := k R
  unfold DeniedStep at bad
  have e : ¬∀ f, Copy (stepUp reg b) R f → (∀ z ∈ R, f z < S) → False :=
    fun t => bad ⟨Finset.mem_insert_self ..,hi,t⟩
  push Not at e
  obtain ⟨f,v,u,_⟩ := e
  have i := Finset.mem_insert_self b (H.filter (a ≤ ·))
  have eq := v.2.1 b i (cov_step reg b).1
  have m (x) (j : x ∈ R) : a ≤ f x := by
    rcases le_or_gt x b with l|l
    · exact (hi _ j).trans_eq (v.2.1 x j (l.trans_lt (cov_step reg b).1)).symm
    exact (h.trans_eq eq.symm).trans (v.1 _ i _ j l).le
  have sub : H ⊆ L ∪ R := by
    intro x j
    rcases lt_or_ge x a with l|l
    exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨j,l⟩),
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨j,l⟩))]
  have w := copy_mono_subset (copy_splice_of_mixedFactPreserved lo hi v
    (fun _ i _ j => (lo _ i).trans_le (m _ j)) ((s.separates reg).mixed lo hi m)) sub
  refine ⟨_,⟨w.1,?_,w.2.2⟩,?_⟩
  · intro x ix t
    split
    · rfl
    next j => exact v.2.1 _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨ix,le_of_not_gt j⟩)) t
  intro x ix
  split
  · next l => exact l.trans s.lt
  next j => exact u x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ix,le_of_not_gt j⟩))

/-- In the upward alternative just b is reset. In the downward
alternative an entire interval above b is mapped strictly below b.
Both alternatives retain everything at or above c on the high side. -/
structure BlockSplit (b c : Ω) (U : Ultrafilter (Ω → Ω)) : Prop where
  lt : b < c
  internal : c < S
  high : ∀ z, c ≤ z → ∀ᶠ f in U.toFilter, c ≤ f z
  moves : (c = stepUp reg b ∧ ∀ᶠ f in U.toFilter, b < f b) ∨
    (∀ z, z < c → ∀ᶠ f in U.toFilter, f z < b)

theorem MinimalSigned.block (v : MinimalSigned b S U) (k : b < S)
    (n : ¬Covers (stepUp reg b) S) : ∃ c, BlockSplit reg b c U := by
  rcases v.free.1.root_cases reg k with t|t
  · have l := v.free.1.pull_lt reg k
    have e := v.proj reg b
    exact ⟨_,t.2,l,fun _ i => v.free.1.pull_high reg (e.trans_lt l) (e.le.trans i),
      Or.inr (fun _ i => pullBound_low reg i)⟩
  have w := v.free.1.root_gap reg n k t.1
  have h := imageRoof_high reg w
  have l := w.trans_le (imageRoof_le reg _ _)
  refine ⟨_,(cov_step reg b).1,l,?_,Or.inl ⟨rfl,h.mono fun _ i => (cov_step reg _).1.trans_le i⟩⟩
  intro z p
  exact (h.and (v.free.1 {b,z})).mono fun _ j =>
    j.1.trans (j.2.1.1 _ (by simp) _ (by simp) ((cov_step reg _).1.trans_le p)).le

#print axioms DeniedStep.denies
#print axioms LastCut.denied_iff
#print axioms MinimalSigned.block

end LogicUnity.CrossRepo.ImageCoreCofinalLift
