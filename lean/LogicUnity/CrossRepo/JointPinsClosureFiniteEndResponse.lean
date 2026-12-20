import LogicUnity.CrossRepo.JointPinsClosureFiniteEndPromote

/-!
# Bounded responses at the new maximum

A marked proper output within the band has input within the band
as well. Above the maximum one can always take responses fixing
the maximum, with the old start fixed or past the finite part.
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

theorem FiniteEndBand.proper (D : FiniteEndBand hreg q d a p c t δ b r)
    (e : E n x y)
    (v : y n < δ) (j : i < n) (g : a ≤ x i) (l : x i ≤ c)
    (M : Marked (Response n x y E E) (y n) d d) : y i ≤ c := by
  classical
  have B := D.band
  have U := D.stuck
  by_contra! h
  have A := B.first.lt.le.trans g
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans A) (l.trans B.high)
  obtain ⟨W,K,T⟩ := D.test hreg
  let F := insert d (insert c (insert (y i) W))
  have D : d ∈ F := by simp [F]
  have H : c ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  have z := e.shape.right _ _ j le_rfl
  obtain ⟨f,V,P,fd⟩ := U.local_respond e v j (A.trans (e.shape.le _ j.le)) u M F (by
    intro x m
    simp only [F,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [A.trans_lt ((e.shape.le _ j.le).trans_lt z),h.trans z,z,(K _ m).trans_lt (h.trans z)])
  have R : Reach (f d) (f (y i)) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (A.trans (e.shape.le _ j.le)) u)
    (fun _ _ => ⟨D,Y⟩)
  rw [V.pin _ j.le Y] at R
  have W' : f d = d ∨ a ≤ f d := fd.eq_or_lt.elim (fun k => Or.inl k.symm)
    (fun k => Or.inr (le_of_not_gt fun l =>
      (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero _ k l (R.lower l.le g)))
  have c' := T F (fun _ i => by simp [F,i]) _ _ P W'
  exact l.not_gt ((c'.trans_lt (P.mono _ H _ Y h)).trans_eq (V.pin _ j.le Y))


theorem FiniteEndBand.response (D : FiniteEndBand hreg q d a p c t δ b r)
    (e : E n x y) (k : c < y n) (v : y n < δ)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      f c = c ∧ (f d = d ∨ r < f d) := by
  classical
  have B := D.band
  have U := D.stuck
  have h := B.step.le.trans B.low
  have z := B.first.lt.le.trans h
  have d' := B.first.lt.le.trans (g.trans (e.shape.le _ j.le))
  have M := D.mark hreg e (D.below.trans k) v j d' l
  obtain ⟨W,K,T⟩ := D.test hreg
  obtain ⟨A,L,J⟩ := B.new_mark hreg U e j g l M
  obtain ⟨Z,V',I⟩ := D.guard hreg
  let G := insert d (insert a (insert b (insert c (insert (y i) (W ∪ (A ∪ (Z ∪ F)))))))
  have D0 : d ∈ G := by simp [G]
  have X : a ∈ G := by simp [G]
  have P : b ∈ G := by simp [G]
  have C' : c ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z' : F ⊆ G := fun _ j => by simp [G,j]
  obtain ⟨f,V,Q,fd⟩ := U.local_respond e v j d' (l.trans B.high) M G (by
    intro x m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m|m|m|m
    exacts [z.trans_lt k,h.trans_lt k,D.step.lt.trans (D.below.trans k),k,
      l.trans_lt k,(K _ m).trans_lt k,L _ m,(V' _ m).trans_lt (D.below.trans k),low _ m])
  have fa := J _ _ V (fun _ j => by simp [G,j])
  have R : Reach (f d) (f (y i)) := Q.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower d' (l.trans B.high)) (fun _ _ => ⟨D0,Y⟩)
  rw [V.pin _ j.le Y] at R
  have R' : f d = d ∨ a ≤ f d := fd.eq_or_lt.elim (fun k => Or.inl k.symm)
    (fun k => Or.inr (le_of_not_gt fun l =>
      (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero _ k l
        (R.lower l.le g)))
  have c' := T G (fun _ i => by simp [G,i]) _ _ Q R'
  have u : f a ≤ c := by
    have t := g.trans (e.shape.le _ j.le)
    have s : f a ≤ f (y i) := t.eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun g => (V.mono _ X _ Y g).le)
    exact (s.trans_eq (V.pin _ j.le Y)).trans ((e.shape.le _ j.le).trans l)
  have R'' : Reach (f a) (f c) := Q.keep _ _ _ (show Reach a c from B.top.1)
    (fun _ _ => ⟨X,C'⟩)
  have fc := le_antisymm (B.top.2 (JointPinsCoreHardWalls.reach_trans
    (Reach.lower B.top.1 fa u) R'')) c'
  have H := Q.restrict Z'
  have fb := ((Q.mono _ P _ C' (D.step.lt.trans D.below)).trans_eq fc).le
  refine ⟨f,⟨H.mono,fun _ i => V.fix _ (Z' i),fun _ k i => V.pin _ k (Z' i),
    H.bound,H.keep⟩,H,fc,?_⟩
  exact R'.imp_right (I _ (fun _ m => by simp [G,m]) _ _ Q fb).2

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.proper
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.response
