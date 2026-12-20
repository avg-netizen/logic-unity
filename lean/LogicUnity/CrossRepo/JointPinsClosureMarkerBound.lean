import LogicUnity.CrossRepo.JointPinsClosureMarkerSystem

/-!
# Rigid inputs are forced lower bounds

Whenever the first forced point has a successor in the test interval,
the motion to the cut can itself be included in the finite test. A
drop at the cut would induce an incoming motion to a rigid input.
The sole possible obstruction is the very last point below the roof.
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


variable {G : Finset Ω → (Ω → Ω) → Prop} {w r : Ω}

include hreg in
theorem MarkerSystem.lower (D : MarkerSystem G a c d p b t)
    (I : InputRigid (o) p) (l : p < w) (j : w ≤ b)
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
  exact incoming_floor hreg I R (descend hreg T.2 (JointPinsCoreHardWalls.reach_refl _)
    (i:=1) (by decide) T.hi T.1)

include hreg in
theorem MarkerSystem.dichotomy (D : MarkerSystem G a c d p b t)
    (I : InputRigid (o) p) :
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
  exact .inl (D.lower hreg I l j M N u)

include hreg in
theorem MarkerSystem.interior (D : MarkerSystem G a c d p b t)
    (I : InputRigid (o) p) (g : b < r) (v : r < a) :
    Marked G a p p :=
  (D.dichotomy hreg I).resolve_right fun h => h.1.2 g v

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MarkerSystem.dichotomy
