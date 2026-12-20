import LogicUnity.CrossRepo.JointPinsClosureFiniteAnchor

/-!
# Consequences of a finite pin before a later input

An input in the finite interval cannot cross below the rigid
point. When the roof is outside the interval such a proper
input is fixed. The first one can be exchanged for the rigid
anchor, keeping all remaining pins and both terminal entries.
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
variable {i : ℕ}

include hreg in
theorem LongRigid.pass (D : LongRigid (o) q) (e : E n x y)
    (j : i < n) (U : FiniteLayer q (y i)) : FiniteLayer q (x i) := by
  have k := e.shape.le _ j.le
  apply U.lower _ k
  rcases k.eq_or_lt with r|r
  · exact U.le.trans_eq r.symm
  exact incoming_floor hreg D.1 (D.2 _ U)
    (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j (e.shape.right _ _ j le_rfl) r)

include hreg in
theorem LongRigid.fixed (D : LongRigid (o) q) (e : E n x y)
    (j : i < n) (U : FiniteLayer q (y i)) (h : ¬NearLayer q (y n)) : x i = y i := by
  obtain ⟨m,A⟩ := D.pass hreg e j U
  exact (e.shape.le _ j.le).eq_or_lt.resolve_right fun k =>
    h (.inr (U.next (finite_motion hreg e j k D.1 (D.2 _ ⟨m,A⟩) A).1))

theorem anchor_mark (e : E n x y) (j : i < n) (u : x i = q) (v : y i = q) :
    Marked (Response n x y E E) (y n) q q := by
  classical
  refine ⟨{q},?_,?_⟩
  · simpa using v.symm.trans_lt (e.shape.right _ _ j le_rfl)
  intro B f H V
  have k := V (Finset.mem_singleton_self _)
  exact ((congrArg f v.symm).trans ((H.pin _ j.le (v.symm ▸ k)).trans u)).ge

theorem marked_finite (e : E n x y) (D : Marked (Response n x y E E) (y n) q q)
    (j : i ≤ n) (U : FiniteLayer q (x i)) : x i = y i := by
  obtain ⟨m,A⟩ := U
  refine (e.shape.le _ j).eq_or_lt.resolve_right ?_
  intro k
  rcases j.eq_or_lt with rfl|j
  · exact finite_end_unmarked e k A D
  exact finite_unmarked e j k A D

include hreg in
theorem LongRigid.anchor (D : LongRigid (o) q) (e : E n x y)
    (j : i < n) (U : FiniteLayer q (y i)) (h : ¬NearLayer q (y n)) :
    ∃ s < n, FiniteLayer q (y s) ∧ x s = y s ∧
      E n (Function.update x s q) (Function.update y s q) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,⟨v,l⟩,m⟩ := (@wellFounded_lt ℕ _ _).has_min
    {s | s ≤ i ∧ q ≤ y s} ⟨i,le_rfl,U.le⟩
  have k := v.trans_lt j
  have P : FiniteLayer q (y s) := U.lower l (v.eq_or_lt.elim
    (fun z => (congrArg y z).le) (fun z => (e.shape.right _ _ z j.le).le))
  have X := D.fixed hreg e k P h
  obtain ⟨b,g⟩ := exists_covBy_of_noMaxOrder (y s)
  exact ⟨s,k,P,X,finite_anchor hreg e k g.lt
    (NearLayer.apart (.inr (P.next g)) h) D P X (fun r u =>
      lt_of_not_ge fun z => m _ ⟨u.le.trans v,z⟩ u)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LongRigid.anchor
