import LogicUnity.CrossRepo.JointPinsClosurePathRigid

/-!
# The marker dichotomy needs rigidity only among earlier starts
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


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

variable {G : Finset Ω → (Ω → Ω) → Prop}

include hreg in
theorem MarkerSystem.path_lower (D : MarkerSystem G a c d p b t)
    (I : PathRigid (o) p) (X : Reach p b) (l : p < w) (j : w ≤ b)
    (M : Marked G a p w) (N : Motion d r p w) (v : r < a) :
    Marked G a p p := by
  classical
  obtain ⟨A,L,K⟩ := M
  let W := insert d (insert p (insert w (insert r (insert b A))))
  refine ⟨W,?_,?_⟩
  · intro z m
    simp only [W,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m
    exacts [D.left.trans (l.trans (N.hi.trans v)),l.trans (N.hi.trans v),
      N.hi.trans v,v,D.high,L _ m]
  intro B f H Y
  have Z : w ∈ B := Y (by simp [W])
  have R := D.reaches j H Z (Y (by simp [W])) (K _ _ H (fun _ m => Y (by simp [W,m])))
  have T := N.map (D.copy _ _ H) (Y (by simp [W])) (Y (by simp [W])) Z (Y (by simp [W]))
  have Q : Reach (f p) (f w) := (D.copy _ _ H).keep _ _ _ (X.lower l.le j)
    (fun _ _ => ⟨Y (by simp [W]),Z⟩)
  exact I.floor hreg R (descend hreg T.2 (reach_refl _)
    (i:=1) (by decide) T.hi T.1) Q

include hreg in
theorem MarkerSystem.path_dichotomy (D : MarkerSystem G a c d p b t)
    (I : PathRigid (o) p) (X : Reach p b) :
    Marked G a p p ∨ b ⋖ a ∧ Motion d a p b := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨w,⟨l,M⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | p ≤ w ∧ Marked G a p w} ⟨b,D.band,D.mark⟩
  have j : w ≤ b := le_of_not_gt (K _ ⟨D.band,D.mark⟩)
  rcases l.eq_or_lt with rfl|l
  · exact .inl M
  obtain ⟨r,s⟩ := exists_covBy_of_noMaxOrder w
  have N := D.rise l j M (fun _ k g h => K _ ⟨k,h⟩ g) s
  rcases (show r ≤ a from le_of_not_gt (s.2 (j.trans_lt D.high))).eq_or_lt with rfl|u
  · have e := j.eq_or_lt.resolve_right fun z => s.2 z D.high
    exact .inr (e ▸ (show w ⋖ r ∧ Motion d r p w from ⟨s,N⟩))
  exact .inl (D.path_lower hreg I X l j M N u)

theorem PathRigid.mark (I : PathRigid (o) p) (h : o < p)
    (e : E n x y) (s : i < n) (g : p ≤ x i) (R : Reach p (y i)) :
    Marked (Response n x y E E) (y n) p p ∨ y i ⋖ y n ∧ Motion (o) (y n) p (y i) :=
  (row_system hreg e s h (R.lower g (e.shape.le _ s.le))).path_dichotomy hreg I R

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MarkerSystem.path_lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MarkerSystem.path_dichotomy
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathRigid.mark
