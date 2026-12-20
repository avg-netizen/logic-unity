import LogicUnity.CrossRepo.JointPinsClosureImmediateDrop

/-!
# Successor closure from lifting the predecessor

No exclusion of movements from the successor to points
beyond its sliding interval is required. Any such row has
an immediate roof. Applying the lower substitution first
makes the output independent of the position of p in the
given positive copy.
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
open JointPinsFiniteGapRigidity
variable {r : Ω}

include hreg in
theorem TerminalLift.rigid (L : TerminalLift q p) (u : q ⋖ p)
    (I : InputRigid (o) q) (N : ∀ c, ¬ Motion (o) c q p) : InputRigid (o) p := by
  classical
  intro c d M
  rcases (u.le_of_lt M.1).eq_or_lt with rfl|l
  · exact N _ M
  obtain ⟨A,W,K⟩ := nonmoving_test hreg M.lo l (fun ⟨_,Y⟩ => I _ _ Y)
  let f := Function.update id q p
  have Z : f q = p := Function.update_self ..
  have g := M.lo.trans l
  have P : PosCopy c (o) A f := by
    refine ⟨OrderOn.top (f:=id) (fun _ _ _ _ h => h) W u.le,
      fun z _ h => (no_bottom hreg z h).elim,?_,?_⟩
    · intro z m
      rcases (W _ m).eq_or_lt with rfl|v
      · exact Z.trans_lt M.hi
      exact (show f z = z from Function.update_of_ne v.ne _ _).trans_lt
        (v.trans (u.lt.trans M.hi))
    exact fun _ _ _ e R => L _ _ _ e (W _ (R _ le_rfl).2)
  exact K A (fun _ m => m) _ _ _ P (Function.update_of_ne g.ne _ _) ⟨c,Z.symm ▸ M⟩

include hreg in
theorem TerminalLift.edges (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q) (J : InputRigid (o) p) :
    EdgeReset q p := by
  classical
  intro b r F f H _ Q P Z n x y e m i j h D
  have W (k) (l : k ≤ n) (Y : y k = p) : False := by
    rcases l.eq_or_lt with rfl|l
    · exact (e.shape.right _ _ j le_rfl).not_ge
        (Y.le.trans (D.elim (fun t => t.ge.trans h.le) Eq.ge))
    have V := (e.shape.le _ l.le).eq_or_lt.resolve_right fun s =>
      J _ _ (Y ▸ descend hreg e (JointPinsCoreHardWalls.reach_refl _) l
        (e.shape.right _ _ l le_rfl) s)
    have X := V.trans Y
    rcases D with a|a
    · obtain rfl : k = i := by
        apply le_antisymm <;> apply le_of_not_gt <;> intro g
        · exact (e.shape.left _ _ g l.le).ne (a.trans X.symm)
        exact (e.shape.left _ _ g j.le).ne (X.trans a.symm)
      exact h.ne V
    exact J _ _ (a ▸ descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
      (e.shape.right _ _ j le_rfl) h)
  have X := D.resolve_right (W _ j.le)
  have g := X.symm.trans_lt h
  have M := finite_motion hreg e j h J (show Reach p (x i) from
    X.symm ▸ JointPinsCoreHardWalls.reach_refl _) (iterSucc_zero.mpr X.symm)
  obtain ⟨s,E'⟩ := immediate_drop hreg A u I e j M.1 X g
  have K := H.keep _ _ _ E' (fun k l => by
    by_cases d : k = i
    · subst k
      rw [Function.update_self]
      exact ⟨Q,(m _ l).2⟩
    rw [Function.update_of_ne d]
    exact m _ l)
  have B : (f ∘ Function.update x i q) i = q := by simp [Z]
  have R := le_of_not_gt (u.2 (Z.ge.trans_lt (H.mono _ Q _ P u.lt)))
  have Y := R.trans_lt (H.mono _ P _ (m _ j.le).2 g)
  have X' : p < (f ∘ Function.update x i q) n := by
    rw [Function.comp_apply,Function.update_of_ne j.ne']
    exact R.trans_lt (H.mono _ P _ (m _ le_rfl).1
      (X.symm.trans_lt (e.shape.left _ _ j le_rfl)))
  have N := finite_motion hreg K j (B.trans_lt (u.lt.trans Y)) I
    (show Reach q ((f ∘ Function.update x i q) i) from
      B.symm ▸ JointPinsCoreHardWalls.reach_refl _) (iterSucc_zero.mpr B.symm)
  refine (L.raise u K j s N.1 B X' Y.le).congr ?_ ?_
  · intro k l
    rw [←update_at_unique e.shape.left j.le X l]
    by_cases z : k = i
    · simp [z]
    simp [z]
  intro k l
  exact (Function.update_of_ne (W _ l) _ _).symm

include hreg in
theorem successor_terminal_lift (u : q ⋖ p) (l : p < a)
    (V : FixedParam a q) (L : TerminalLift q p)
    (N : ∀ c, ¬ Motion (o) c q p) : FixedParam a p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra K
  have A := canSlideUp_of_lowerPin_and_not_fixedParam
    (fun _ h => V.mono_left (u.le_of_lt h)) l ⟨q,u.lt⟩ ((lowerPin_of_covBy u).below _) K
  have I : InputRigid (o) q :=
    fun _ _ M => K (successor_of_motion hreg u l V M)
  exact K (successor_edges hreg u l V N (L.edges hreg u A I (L.rigid hreg u I N)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.edges
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_terminal_lift
