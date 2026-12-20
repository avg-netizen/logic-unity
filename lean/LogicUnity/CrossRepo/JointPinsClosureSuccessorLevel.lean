import LogicUnity.CrossRepo.JointPinsClosureSingleProper

/-!
# Successor closure at an absolute level

The reset of one point works at every absolute level, including
levels supporting lower motion. No quietness assumption is used.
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


open JointPinsSuccInsertInduction (CanSlideUp canSlideUp_of_lowerPin_and_not_fixedParam)

theorem SinglePoint.reset (D : SinglePoint q p) (a : Ω) : OneReset q p a := by
  classical
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro r F f H Q P Z
    have O := update_order D.next H.mono Q P Z
    have g := le_of_not_gt (D.next.2 (Z.ge.trans_lt (H.mono _ Q _ P D.next.lt)))
    refine ⟨O,?_,?_,?_⟩
    · intro z m h
      by_cases t : z = p
      · simp [t]
      exact (Function.update_of_ne t _ _).trans (H.fix _ m h)
    · intro z m
      by_cases t : z = p
      · rw [t,Function.update_self]
        exact g.trans_lt (H.bound _ P)
      rw [Function.update_of_ne t]
      exact H.bound _ m
    intro n x y e M
    by_cases U : y n = p
    · have V := image_shape e.shape O M
      exact (E.refl V.left).congr (fun _ _ => rfl)
        (fun _ j => congrArg _ (D.terminal _ _ _ e U _ j))
    by_cases V : ∃ i < n, y i = p
    · obtain ⟨i,j,l⟩ := V
      exact D.proper ih e M H Q P Z j ((D.rigid _ _ _ e _ j.le).mpr l) l
    have G (i) (j : i ≤ n) : y i ≠ p := j.eq_or_lt.elim
      (fun h => h.symm ▸ U) (fun k e => V ⟨_,k,e⟩)
    exact (H.keep _ _ _ e M).congr
      (fun _ j => (Function.update_of_ne (fun d => G _ j ((D.rigid _ _ _ e _ j).mp d)) _ _).symm)
      (fun _ j => (Function.update_of_ne (G _ j) _ _).symm)

theorem SinglePoint.age (D : SinglePoint q p) (l : p < a) (V : Age q a b) :
    Age p a b := by
  classical
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l.trans_le V.le
  · intro i h
    interval_cases i
    exacts [le_rfl,V.le]
  intro F low
  let B := insert q (insert p F)
  have Q : q ∈ B := by simp [B]
  have P : p ∈ B := by simp [B]
  have Z : F ⊆ B := fun _ m => by simp [B,m]
  obtain ⟨f,H⟩ := E.respond V B (by
    intro z m
    simp only [B,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [V.lo.trans_le V.le,l.trans_le V.le,low _ m])
  have G : PosCopy a q B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have fq : f q = q := H.pin 0 (by decide) Q
  have K := (D.reset a q B f G Q P fq).restrict Z
  refine ⟨_,K.mono,?_,?_,K.bound,K.keep⟩
  · intro z m u
    rcases (D.next.le_of_lt u).eq_or_lt with rfl|t
    · exact (Function.update_of_ne D.next.lt.ne _ _).trans fq
    exact K.fix _ m t
  intro i h m
  interval_cases i
  · exact Function.update_self ..
  exact (lt_irrefl b (low _ m)).elim

include hreg in
theorem successor_level_fixed (L : Level q) (w : q ⋖ p)
    (l : p < a) (V : FixedParam a q) : FixedParam a p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra K
  have A := canSlideUp_of_lowerPin_and_not_fixedParam
    (fun _ h => V.mono_left (w.le_of_lt h)) l ⟨q,w.lt⟩ ((lowerPin_of_covBy w).below _) K
  have D : SinglePoint q p := by
    refine ⟨w,fun _ _ _ e _ j => level_pair hreg L w e j,
      fun _ _ _ e => level_terminal hreg L w A e,?_⟩
    intro n x y e i j z F low
    exact level_fix_bounded L w e (z.symm.trans_lt (e.shape.right _ _ j le_rfl)).le
      (.inr ⟨i,j,(level_pair hreg L w e j.le).mpr z,z⟩) low
  exact K (fun b u => D.age l (V b u))

theorem predecessor_not_level (gap : S < C) (w : q ⋖ leastFailParam hreg gap) :
    ¬ Level q :=
  fun L => leastFailParam_not_fixedParam hreg gap
    (successor_level_fixed hreg L w (leastFailParam_lt_stageOne hreg gap)
      (fixedParam_of_lt_leastFailParam hreg gap w.lt))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_level_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.predecessor_not_level
