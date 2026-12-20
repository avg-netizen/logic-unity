import LogicUnity.CrossRepo.JointPinsClosureSuccessor
import LogicUnity.CrossRepo.JointPinsLeastTrapAndHardRowStructure

/-!
# Pulling a movement back through a reach

If the input of a motion is reached from an intermediate point,
move the input back to that point and take its successor as roof.
When a first failed parameter has a recurrent predecessor, this
gives a barrier throughout the entire sliding interval.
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


open JointPinsSuccInsertInduction JointPinsLeastTrapAndHardRowStructure
variable {i : ℕ} {r : Ω}

include hreg in
theorem pull_reach (M : Motion (o) a b c) (R : Reach q c)
    (l : b < q) (w : q ⋖ p) : Motion (o) p b q := by
  classical
  have qc : q ≤ c := R.shape.le 0 le_rfl
  have oq := M.lo.trans l
  refine ⟨l,unfold_E.mpr ⟨trip_shape M.lo l.le w.lt,?_⟩⟩
  intro F low
  have B (z) (m : z ∈ F) := w.le_of_lt (low z m)
  let G := insert q (insert c F)
  have i : q ∈ G := by simp [G]
  have j : c ∈ G := by simp [G]
  have d : F ⊆ G := fun _ v => by simp [G,v]
  obtain ⟨f,H,fo,fc⟩ := M.copy hreg (F:=G) (by
    intro z h
    simp only [G,Finset.mem_insert] at h
    rcases h with rfl|rfl|h
    exacts [qc.trans_lt M.hi,M.hi,((B _ h).trans qc).trans_lt M.hi])
  have V : Reach (f q) b := by
    have K : Reach (f q) (f c) := H.keep _ _ _ R (fun _ _ => ⟨i,j⟩)
    rwa [fc] at K
  have E' := H.restrict d
  have O : OrderOn F f := E'.mono
  have m := O.top B (show f q ≤ b from V.shape.le 0 le_rfl)
  refine ⟨Function.update f q b,m,?_,?_,?_,?_⟩
  · intro z _ t
    exact (no_bottom hreg z t).elim
  · intro z h u
    interval_cases z
    · exact (Function.update_of_ne oq.ne _ _).trans fo
    · exact Function.update_self _ _ _
    exact (lt_irrefl p (low _ u)).elim
  · intro z h
    change Function.update f q b z < p
    rcases (B _ h).eq_or_lt with eq|t
    · rw [eq,Function.update_self]
      exact l.trans w.lt
    rw [Function.update_of_ne t.ne]
    exact ((H.mono _ (d h) _ j (t.trans_le qc)).trans_eq fc).trans (l.trans w.lt)
  exact fun _ _ _ e g => (top_iff O B g V).mpr (E'.keep _ _ _ e g)

theorem predecessor_no_cross (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (e : E n x y) (j : i < n) (v : x i < q) (R : Reach q (y i)) : False := by
  have D := v.trans_le (show q ≤ y i from R.shape.le 0 le_rfl)
  have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) D
  have N := pull_reach hreg M R v w
  exact v.ne (predecessor_fixed hreg gap w N.2 (i:=1) (by decide) rfl)

theorem predecessor_band (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (R : Recurrent q) (e : E n x y) (j : i < n)
    (v : y i ≤ leastTrap (leastFailParam_lt_stageOne hreg gap).le)
    (u : x i < q) : y i < q := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have t := (leastFailParam_lt_stageOne hreg gap).le
  have g := canSlideUp_stageOne_leastFailParam hreg gap ((lowerPin_of_covBy w).below (S))
  have D := (reach_iff_at_leastTrap t g w.lt)
  have B : Reach q (leastTrap t) := by
    have A := (next_iff w).mpr R
    exact D.mp A
  exact lt_of_not_ge fun h => predecessor_no_cross hreg gap w e j u (B.lower h v)

theorem predecessor_band_high (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (R : Recurrent q) (e : E n x y) (j : i < n) (g : S ≤ y n)
    (v : y i ≤ leastTrap (leastFailParam_lt_stageOne hreg gap).le)
    (u : x i < leastFailParam hreg gap) :
    y i < leastFailParam hreg gap := by
  rcases (w.le_of_lt u).eq_or_lt with t|t
  · exact ((predecessor_high hreg gap w e j g).mp t).trans_lt w.lt
  exact (predecessor_band hreg gap w R e j v t).trans w.lt

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.pull_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosure.predecessor_band_high
