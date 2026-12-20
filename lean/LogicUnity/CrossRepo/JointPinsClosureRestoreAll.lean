import LogicUnity.CrossRepo.JointPinsClosureRestoreHigh

/-!
# Restoring a tested segment in every supported row

Rows entirely below the cut are unchanged. For crossing terminal
pairs use the lower tests to reduce to a low prefix in the initial
reach. Rows with high source use the last changed proper pin.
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


variable {F : Finset Ω} {f : Ω → Ω} {u : Ω}

theorem StartReach.rigid_through (T : StartReach (o) q p t)
    (A : Aligned q t c) (Z : Quiet q c) (G : Guarded q a) (v : a ≤ t)
    (e : E n x y) (b : y n < c) (j : q ≤ y n) :
    ∀ i < n, x i ≤ a → x i = y i := by
  intro i k l
  rcases lt_trichotomy (x i) q with d|d|d
  · exact Z _ _ _ e j b _ k d
  · exact d.trans ((T.q_iff hreg e k).mp d).symm
  exact T.held hreg A e b k d (l.trans v) (G _ d l)

theorem StartReach.keep_segment (T : StartReach (o) q p t)
    (L : LimitOfTops q) (A : Aligned q t c) (Z : Quiet q c)
    (G : Guarded q a) (K : Step a) (g : q < a) (v : a ≤ t)
    (e : E n x y) (b : y n < c) (m : On F n x y)
    (H : PosCopy u q F f) (Q : q ∈ F) (P : a ∈ F) (fq : f q = q)
    (D : ∀ z ∈ F, q < z → z ≤ a → PastStep q a z (f z))
    (J : AlignedSteps q a t u) :
    E n (restoreThrough a f ∘ x) (restoreThrough a f ∘ y) := by
  classical
  have W := H.keep _ _ _ e m
  have V (z) (i : z ∈ F) (k : q ≤ z) (h : z ≤ t) : Reach q (f z) := by
    have r : Reach (f q) (f z) :=
      H.keep _ _ _ (T.high.lower k h) (fun _ _ => ⟨Q,i⟩)
    rwa [fq] at r
  have R (z) (i : z ∈ F) (l : z ≤ a) : PastStep q a z (f z) ∧ f z ≤ t := by
    rcases lt_or_ge z q with r|r
    · have eq := H.fix z i r
      exact ⟨.inl eq.symm,eq.le.trans (l.trans v)⟩
    refine ⟨?_,le_of_not_gt fun j => (g.le.trans v).not_gt
      (Level.above T.lvl (V z i r (l.trans v)) le_rfl j)⟩
    rcases r.eq_or_lt with d|d
    · subst z; exact .inl fq.symm
    exact D z i d l
  have M := restore_order H.mono P (D _ P g le_rfl).le
  rcases le_or_gt (y n) a with l|l
  · have Y (i) (j : i ≤ n) : y i ≤ a := by
      rcases j.eq_or_lt with rfl|j
      exacts [l,(e.shape.right _ _ j le_rfl).le.trans l]
    exact e.congr (fun _ j => (show restoreThrough a f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough a f _ = _ from if_pos (Y _ j)).symm)
  have d := T.rigid_through hreg A Z G v e b (g.trans l).le
  rcases lt_or_ge a (x n) with k|k
  · exact restore_high J e m W (H.bound _ (m _ le_rfl).2) k M R d
  have h : y n ≤ t :=
    le_of_not_gt fun z => (k.trans v).not_gt (Level.above T.lvl e le_rfl z)
  have B := V _ (m _ le_rfl).2 (g.trans l).le h
  have U : q ≤ x n := le_of_not_gt fun j =>
    (g.trans l).not_ge (enough_levels L _ _ _ e _ le_rfl j).le
  have X (i) (j : i < n) : x i < a := (e.shape.left _ _ j le_rfl).trans_le k
  have E' : At n x y (x n) (f (y n)) := by
    rcases U.eq_or_lt with r|r
    · exact fixed_terminal e rfl (fun i j => d _ j (X _ j).le) (r ▸ B)
    obtain ⟨j,L'⟩ := T.low_terminal hreg A G K v e b r k l
    have Y : x n ≤ f (x n) := (R _ (m _ le_rfl).1 k).1.le
    have Y' : x n ≤ f (y n) := Y.trans (W.shape.le _ le_rfl)
    have Z' (i) (j : i < n) : (f ∘ y) i < q :=
      (H.fix _ (m _ j.le).2 (L' _ j)).trans_lt (L' _ j)
    have D' := shorten_terminal W j B (r.le.trans Y) Z' r.le Y' le_rfl
    refine E.congr D' ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · simp
    · simp [j.ne,H.fix _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (L' _ j))]
    · simp
    simp [j.ne,H.fix _ (m _ j.le).2 (L' _ j)]
  refine E.congr E' ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [restoreThrough,k]
  · simp [restoreThrough,j.ne,(X _ j).le]
  · simp [restoreThrough,l.not_ge]
  have y' := (d _ j (X _ j).le).ge.trans (X _ j).le
  simp [restoreThrough,j.ne,y']

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.keep_segment
