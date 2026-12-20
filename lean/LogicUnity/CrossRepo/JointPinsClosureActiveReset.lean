import LogicUnity.CrossRepo.JointPinsClosureActiveFixed

/-!
# Simultaneous restoration of the active interval

The induction is on the target bound of the copy. Fixed proper
occurrences invoke the induction hypothesis, and moving or terminal
occurrences use only the entry substitutions.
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


open JointPinsSuccInsertInduction (leastTrap leastTrap_isTrap leastTrap_gt_and_limit)

theorem OpenSlide.reset (D : OpenSlide (o) q p a)
    (L : ∀ z < d, ∃ v, z < v ∧ v < d)
    (R : EntryRule (o) q p d) (c : Ω) : ActiveReset (o) q p d c := by
  classical
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro r F f B
    refine ⟨active_order (o) B.toRootMap,?_,fun _ => active_bound (o) B.toRootMap,?_⟩
    · intro z m h
      by_cases k : ActivePin (o) q z
      · exact active_in k
      exact (active_out k).trans (B.copy.fix _ m h)
    intro n x y e M
    by_cases K : OutsideActive (o) q n x y
    · exact B.terminal hreg D R e M K
    have V : ∃ i < n, ActivePin (o) q (x i) ∨ ActivePin (o) q (y i) := by
      by_contra! N
      exact K N
    obtain ⟨i,j,U⟩ := V
    rcases (e.shape.le _ j.le).eq_or_lt with k|k
    · exact B.fixed_pair hreg D L ih e M j (U.elim (fun v => k ▸ v) id) k
    have X : ActivePin (o) q (x i) := U.elim id (fun v =>
      v.lower ((D.floor hreg).pass hreg e j v.1).le k.le)
    exact B.moved_pin hreg D R e M j X k

theorem OpenSlide.restore (D : OpenSlide (o) q p a)
    (R : EntryRule (o) q p (leastTrap D.bound)) (F : Finset Ω) :
    ∃ f, PosCopy a p F f ∧ f p = p := by
  classical
  obtain ⟨_,_,L⟩ := leastTrap_gt_and_limit D.bound D.slide
  obtain ⟨_,_,W,_,J⟩ := leastTrap_isTrap D.bound
  let A := insert (o) (insert q (insert p (F ∪ W)))
  obtain ⟨B,I,C',_⟩ := close_test A
  have O : o ∈ B := I (by simp [A])
  have T : q ∈ B := I (by simp [A])
  have P : p ∈ B := I (by simp [A])
  have Z : F ⊆ B := fun _ m => I (by simp [A,m])
  have V : W ⊆ B := fun _ m => I (by simp [A,m])
  obtain ⟨f,hf,_⟩ := D.slide B P
  have H : PosCopy a p B f := ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2⟩
  have U := H.restrict V
  have M : ActiveCopy (o) q p (leastTrap D.bound) a p B f :=
    ⟨⟨H,C',T,H.fix _ T D.step.lt⟩,O,
      H.fix _ O ((botElem_le hreg q).trans_lt D.step.lt),P,J f ⟨U.mono,U.fix,U.bound,U.keep⟩⟩
  exact ⟨_,(D.reset hreg L R a _ _ _ M).restrict Z,active_in (.first _ D.step)⟩

theorem OpenSlide.fixed_param (D : OpenSlide (o) q p a)
    (R : EntryRule (o) q p (leastTrap D.bound)) : FixedParam a p := by
  have h := (leastTrap_gt_and_limit D.bound D.slide).1.trans_le
    (leastTrap_isTrap D.bound).2.1
  intro b v
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k u
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact h
  · intro i j k u
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact h.trans_le v
  · intro i u
    interval_cases i
    exacts [le_rfl,v]
  intro F low
  obtain ⟨f,H,P⟩ := D.restore hreg R F
  refine ⟨f,H.mono,H.fix,?_,H.bound,H.keep⟩
  intro i k m
  interval_cases i
  · exact P
  exact (lt_irrefl _ (low _ m)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.reset
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.fixed_param
