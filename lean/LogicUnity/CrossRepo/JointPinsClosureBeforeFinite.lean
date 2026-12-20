import LogicUnity.CrossRepo.JointPinsClosureSlideBefore

/-!
# No earlier movement below a finite input

A response at a finite proper input sends the rigid point down
or fixes it. Its image reaches the rigid point, so on the smaller
test the image can be raised back. This converts any earlier
movement into one before a fixed anchor.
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
open JointPinsSuccInsertInduction (CanSlideUp insertAt insertAt_lt insertAt_self)
variable {i j : ℕ}

include hreg in
theorem finite_drop_response (D : LongRigid (o) q) (w : q ⋖ p)
    (e : E n x y) (u : i < n) (U : FiniteLayer q (y i))
    (l : y j < q) (s : j < i)
    (F : Finset Ω) (low : ∀ z ∈ F, z < p) :
    ∃ f, Response 2 (triple (o) (x j) p) (triple (o) (y j) p) E E F f ∧ f q = q := by
  classical
  have r := e.shape.right _ _ u le_rfl
  have h := U.le.trans_lt r
  have c := (D.pass hreg e u U).le
  have R := D.2 _ U
  obtain ⟨m,K⟩ := U
  have J := finite_interval K
  let B := insert (o) (insert (y j) (F ∪ J.toFinset))
  have Z : F ⊆ B := fun _ t => by simp [B,t]
  have T (z) (k : q ≤ z) (b : z ≤ y i) : z ∈ B := by
    have m := J.mem_toFinset.mpr ⟨k,b⟩
    simp [B,m]
  have Q := T _ le_rfl (iterSucc_le K)
  have Y := T _ (iterSucc_le K) le_rfl
  obtain ⟨f,H⟩ := e.respond B (by
    intro z b
    simp only [B,Finset.mem_insert,Finset.mem_union] at b
    rcases b with rfl|rfl|b|b
    exacts [(botElem_le hreg _).trans_lt h,l.trans h,(w.le_of_lt (low _ b)).trans_lt h,
      (J.mem_toFinset.mp b).2.trans_lt r])
  have I := H.pin _ u.le Y
  have P := steps_upper ⟨m,K⟩ H.mono T (I.le.trans (e.shape.le _ u.le))
  have A : Reach (f q) (f (y i)) := H.keep _ _ _ R (fun _ _ => ⟨Q,Y⟩)
  have G : Reach (f q) q := A.lower P (c.trans_eq I.symm)
  have O : OrderOn F f := fun _ m _ k => H.mono _ (Z m) _ (Z k)
  have L (z) (m : z ∈ F) := w.le_of_lt (low _ m)
  refine ⟨Function.update f q q,⟨O.top L P,?_,?_,?_,?_⟩,Function.update_self ..⟩
  · exact fun z _ b => (no_bottom hreg z b).elim
  · intro b t g
    interval_cases b
    · exact (Function.update_of_ne ((botElem_le hreg _).trans_lt l).ne _ _).trans
        (response_bot hreg e H (Z g))
    · exact (Function.update_of_ne l.ne _ _).trans (H.pin _ (s.le.trans u.le) (Z g))
    exact (lt_irrefl p (low _ g)).elim
  · intro z g
    change Function.update f q q z < p
    rcases (L _ g).eq_or_lt with d|d
    · rw [d,Function.update_self]
      exact w.lt
    rw [Function.update_of_ne d.ne]
    exact (H.mono _ (Z g) _ Q d).trans (P.trans_lt w.lt)
  exact fun _ _ _ a b => (top_iff O L b G).mpr
    (H.keep _ _ _ a (fun _ k => ⟨Z (b _ k).1,Z (b _ k).2⟩))

include hreg in
theorem slide_before_finite (A : CanSlideUp a p) (w : q ⋖ p)
    (D : LongRigid (o) q) (e : E n x y) (u : i < n)
    (U : FiniteLayer q (y i)) (s : j < i) (l : y j < q) : x j = y j := by
  have v := s.trans u
  refine (e.shape.le _ v.le).eq_or_lt.resolve_right ?_
  intro g
  have N := descend hreg e (JointPinsCoreHardWalls.reach_refl _) v
    (e.shape.right _ _ v le_rfl) g
  have R := finite_drop_response hreg D w e u U l s
  have M : Motion (o) p (x j) (y j) := by
    refine ⟨g,unfold_E.mpr ⟨trip_shape N.lo g.le (l.trans w.lt),?_⟩⟩
    intro F low
    obtain ⟨f,H,_⟩ := R F low
    exact ⟨f,H⟩
  have B := insert_last M.2 (by decide) w.lt (by
    intro i h
    interval_cases i
    exacts [N.lo.trans (g.trans l),g.trans l])
    le_rfl w.lt (fun F low => by
      obtain ⟨f,H,t⟩ := R F low
      exact ⟨f,H,fun _ => t⟩)
  have H := slide_before A w B (i:=2) (j:=1) (by decide) (by decide)
    (insertAt_self ..) (insertAt_self ..)
  rw [insertAt_lt (show 1 < 2 by decide),insertAt_lt (show 1 < 2 by decide)] at H
  exact g.ne H

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.slide_before_finite
