import LogicUnity.CrossRepo.JointPinsClosureQuietBase

/-!
# Inserting the successor at a quiet limit

At each induction step use the preceding fixed-limit response,
then lower its successor. The induction is on copied roofs, so
it only needs quietness below the current ceiling.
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


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem StartReach.insert_quiet (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Q0 : Quiet q c) (nz : o < q) (w : t ⋖ d) (e : E n x y) (b : y n < c) :
    InsertAt q p d n x y := by
  classical
  suffices main : ∀ a < c, ∀ n (x y : ℕ → Ω), E n x y → y n = a → InsertAt q p d n x y
      from main _ b _ _ _ e rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro u n x y e g i j pr rd eq low0
    subst a
    have yp (k) (h : k < i) := (low0 _ h).trans_lt T.next.lt
    have xp (k) (h : k < i) := (e.shape.le _ (h.le.trans j.le)).trans_lt (yp _ h)
    refine unfold_E.mpr ⟨⟨update_inc e.shape.left pr xp,
      update_inc e.shape.right (pr.trans_eq eq) yp,?_⟩,?_⟩
    · intro k u
      by_cases h : k = i
      · simp [h]
      rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e.shape.le _ u
    intro F low
    rw [Function.update_of_ne j.ne'] at low
    have yb := e.shape.right _ _ j le_rfl
    have py := pr.trans_eq eq
    have qy := T.next.lt.trans_le py
    have leT : y i ≤ t := w.le_of_lt (eq.ge.trans_lt rd)
    let A := insert q (insert p (insert (y i) F))
    have B : F ⊆ A := fun _ m => by simp [A,m]
    have Q : q ∈ A := by simp [A]
    have P : p ∈ A := by simp [A]
    have R : y i ∈ A := by simp [A]
    obtain ⟨f,H,fq⟩ := T.ready hreg L Q0 nz e u i j qy leT A (by
      intro z m
      simp only [A,Finset.mem_insert] at m
      rcases m with rfl|rfl|rfl|m
      exacts [qy.trans yb,py.trans_lt yb,yb,low _ m])
    have V : PosCopy (x n) (x 0) A f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have fr := (H.pin _ j.le R).trans eq
    have fp : f p < d := by
      rcases py.eq_or_lt with m|m
      · exact (congrArg f m).trans_lt (fr.trans_lt (eq.ge.trans_lt rd))
      exact (H.mono _ P _ R m).trans (fr.trans_lt (eq.ge.trans_lt rd))
    have mo := update_order T.next V.mono Q P fq
    refine ⟨Function.update f p p,fun _ m _ k => mo _ (B m) _ (B k),?_,?_,?_,?_⟩
    · intro z m h
      by_cases Z : z = p
      · simp [Z]
      rw [Function.update_of_ne Z]
      exact H.fix z (B m) (h.trans_le (by
        by_cases z : 0 = i
        · subst i; simpa using pr
        rw [Function.update_of_ne z]))
    · intro k u m
      by_cases z : k = i
      · subst k; simp
      rw [Function.update_of_ne z] at m ⊢
      have h : y k ≠ p := by
        rcases lt_or_gt_of_ne z with l|l
        · exact (yp _ l).ne
        exact (py.trans_lt (e.shape.right _ _ l u)).ne'
      rw [Function.update_of_ne h,Function.update_of_ne z]
      exact H.pin _ u (B m)
    · intro z m
      rw [Function.update_of_ne j.ne']
      by_cases z' : z = p
      · subst z; simpa using pr.trans_lt (e.shape.left _ _ j le_rfl)
      rw [Function.update_of_ne z']
      exact H.bound _ (B m)
    intro m X Y W g
    have mem : On A m X Y := fun _ k => ⟨B (g _ k).1,B (g _ k).2⟩
    refine T.keep hreg W mem V Q P fq fp ?_
    have roof := (H.bound _ (mem _ le_rfl).2).trans_le (e.shape.le _ le_rfl)
    exact ih _ roof (roof.trans u) m _ _
      (H.keep _ _ _ W mem) rfl

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.insert_quiet
