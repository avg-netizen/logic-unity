import LogicUnity.CrossRepo.JointPinsClosureFiniteDrop

/-!
# Exact response images between finite markers

At any tested position, a marked lower bound and an unmarked
upper bound a finite distance above it give a common exact image.
If the position is strictly higher, this yields a motion at the
original roof, with no shortening.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsFiniteGapRigidity
variable {w : Ω}

def ExactImage (n : ℕ) (x y : ℕ → Ω) (v w : Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ f w = v

theorem FiniteLayer.exact_image (U : FiniteLayer q b)
    (D : Marked (Response n x y E E) (y n) q w)
    (K : ¬Marked (Response n x y E E) (y n) b w) :
    ∃ v, q ≤ v ∧ v < b ∧ ExactImage n x y v w := by
  classical
  obtain ⟨m,H⟩ := U
  induction m generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp H
    exact (K D).elim
  | succ m ih =>
    obtain ⟨v,L,R⟩ := H
    by_cases J : Marked (Response n x y E E) (y n) v w
    · obtain ⟨A,T,P⟩ := J
      refine ⟨v,iterSucc_le L,R.lt,?_⟩
      intro F low
      unfold Marked at K
      push Not at K
      obtain ⟨B,f,S',Y,V⟩ := K (A ∪ F) (fun _ k =>
        (Finset.mem_union.mp k).elim (T _) (low _))
      have W : PosCopy (x n) (x 0) B f := ⟨S'.mono,S'.fix,S'.bound,S'.keep⟩
      have Z : F ⊆ B := fun _ k => Y (Finset.mem_union_right _ k)
      have X := W.restrict Z
      exact ⟨f,⟨X.mono,X.fix,fun _ k h => S'.pin _ k (Z h),X.bound,X.keep⟩,
        le_antisymm (R.le_of_lt V) (P _ _ S' (fun _ k => Y (Finset.mem_union_left _ k)))⟩
    obtain ⟨s,a,h,H'⟩ := ih J L
    exact ⟨s,a,h.trans R.lt,H'⟩

include hreg in
theorem ExactImage.motion (V : ExactImage n x y b w) (e : E n x y)
    (l : b < w) (h : w < y n) : Motion (o) (y n) b w := by
  classical
  have s := (botElem_le hreg b).trans_lt l
  have nz : o < b := by
    obtain ⟨f,H,J⟩ := V {o,w} (by
      intro z m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl
      exacts [s.trans h,h])
    exact (response_bot hreg e H (by simp)).symm.trans_lt
      ((H.mono _ (by simp) _ (by simp) s).trans_eq J)
  refine ⟨l,unfold_E.mpr ⟨trip_shape nz l.le h,?_⟩⟩
  intro F low
  obtain ⟨f,H,J⟩ := V F low
  refine ⟨f,H.mono,fun z _ t => (no_bottom hreg z t).elim,?_,
    fun _ m => (H.bound _ m).trans_le (e.shape.le _ le_rfl),H.keep⟩
  intro i j m
  interval_cases i
  · exact response_bot hreg e H m
  · exact J
  exact (lt_irrefl _ (low _ m)).elim

theorem no_mark_under_pin (e : E n x y) {i : ℕ} (j : i < n) (h : w < y i) :
    ¬ Marked (Response n x y E E) (y n) (x i) w := by
  classical
  rintro ⟨A,L,H⟩
  let B := insert w (insert (y i) A)
  have Y : y i ∈ B := by simp [B]
  have l := e.shape.right _ _ j le_rfl
  obtain ⟨f,V⟩ := e.respond B (by
    intro z m
    simp only [B,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [h.trans l,l,L _ m])
  exact (H _ _ V (fun _ m => by simp [B,m])).not_gt
    ((V.mono _ (by simp [B]) _ Y h).trans_eq (V.pin _ j.le Y))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteLayer.exact_image
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ExactImage.motion
