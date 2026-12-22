import LogicUnity.CrossRepo.JointPinsClosureTwinThreshold

/-!
# Resetting finite prefixes at a moving accumulation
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

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

theorem GuardTail.fix_prior (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (M : AnyMotion (o) d b) (e : E n x y) (s : i < n)
    (R : Reach b (y n)) (H : b ≤ y i) (B : y n ≤ t)
    (N : Marked (Response n x y E E) (y n) d d)
    (p : m < n) (g : d ≤ x m) (v : x m < b) (L : a < b) :
    FixThrough a n x y := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,h,u,T,Y⟩ := D.tail _ (max_lt v L)
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  have k' := le_of_not_gt (K.2 u)
  have a' := (le_max_left _ _).trans_lt h
  have l' := (le_max_right _ _).trans h.le
  have z := g.trans_lt a'
  have P := pull_reach hreg M.choose_spec T z K
  have D' := Y.restrict z.le (reach_trans T R) (B.trans_lt U.base.bound) B (.inr K)
    (QuietObstruction.safe_succ hreg U ⟨_,P⟩ K (k'.trans D.bound))
  obtain ⟨w,W⟩ := exists_covBy_of_noMaxOrder (y n)
  have J := k'.trans_lt (H.trans_lt (e.shape.right _ _ s le_rfl))
  exact (D'.fix_below hreg U B w (fun _ g => W.le_of_lt g) e J W.lt s (u.le.trans H)
    N ⟨m,p,g,a'.le.trans K.le⟩).smaller (l'.trans K.le)

/-- Two copies of one finite support agree above b. The second
one fixes points below b. Transport an ordinary row from the first
copy to the second. -/
theorem replace_low (e : E n x y) (m : On F n x y)
    (P : OrderOn F f) (B : b ∈ F) (X : f b = b)
    (h₀ : d < b) (H : b ≤ x n)
    (G : ∀ i ≤ n, x i < b → x i = y i)
    (T : ∀ a < b, FixThrough a n (f ∘ x) (f ∘ y)) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have Y (a) (h : b ≤ a) : restoreThrough b f a = f a := by
    rcases h.eq_or_lt with rfl|h
    exacts [(show restoreThrough b f _ = _ from if_pos le_rfl).trans X.symm,if_neg h.not_ge]
  have V := H.trans (e.shape.le _ le_rfl)
  have bv : restoreThrough b f (y n) = f (y n) := Y _ V
  have h : ∃ a < b, ∀ z ∈ F, z < b → z ≤ a := by
    let A := F.filter (· < b)
    by_cases Q : A.Nonempty
    · exact ⟨A.max' Q,(Finset.mem_filter.mp (A.max'_mem Q)).2,
        fun _ i p => A.le_max' _ (Finset.mem_filter.mpr ⟨i,p⟩)⟩
    exact ⟨d,h₀,fun _ i p => (Q ⟨_,Finset.mem_filter.mpr ⟨i,p⟩⟩).elim⟩
  obtain ⟨a,g,W⟩ := h
  refine unfold_E.mpr ⟨image_shape e.shape (restore_order P B X.ge) m,?_⟩
  intro J L
  obtain ⟨w,R,Z⟩ := T a g J (fun _ i => (L _ i).trans_eq bv)
  refine ⟨_,R.mono,?_,?_,?_,R.keep⟩
  · intro z p l
    change z < restoreThrough b f (x 0) at l
    rcases lt_or_ge (x 0) b with u|u
    · rw [show restoreThrough b f (x 0) = x 0 from if_pos u.le] at l
      exact Z _ p (l.le.trans (W _ (m _ (Nat.zero_le _)).1 u))
    exact R.fix _ p (l.trans_eq (Y _ u))
  · intro i k a'
    change restoreThrough b f (y i) ∈ J at a'
    change w (restoreThrough b f (y i)) = restoreThrough b f (x i)
    rcases lt_or_ge (x i) b with r|r
    · rw [← G i k r,show restoreThrough b f (x i) = x i from if_pos r.le] at a' ⊢
      exact Z _ a' (W _ (m _ k).1 r)
    rw [Y _ (r.trans (e.shape.le _ k))] at a' ⊢
    rw [Y _ r]
    exact R.pin _ k a'
  exact fun _ i => (R.bound _ i).trans_eq (Y _ H).symm

#print axioms GuardTail.fix_prior
#print axioms replace_low

end LogicUnity.CrossRepo.JointPinsClosure
