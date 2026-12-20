import LogicUnity.CrossRepo.JointPinsClosureWard

/-!
# Lowering a movement by reflecting its output mark

One mark at the output suffices for lowering, just as one mark at
the input suffices for lifting. Consequently a mixed proper pair
above a cut forces arbitrarily long chains there whenever the initial
segment through the output reflects single marks. The row roof need
not be reached by the cut.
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


open JointPinsOneMarkFixedParamBridge

include hreg in
theorem lower_mark (M : Motion d b p q) (H : OneMark a p) (l : q < a) (u : a ≤ b) :
    Motion (o) a p q := by
  refine (motion_iff hreg ((botElem_le hreg d).trans_lt M.lo) M.1 l).mpr ?_
  intro k D j R
  exact H _ _ _ ((Send.includes M.2) _ _ _ (R.raise u)).holds

include hreg in
theorem lower_chain (M : Chain d b n p) (H : ∀ r < p, OneMark a r)
    (l : p < a) (u : a ≤ b) : Chain (o) a n p := by
  induction M with
  | base => exact .base l
  | step e _ ih =>
    exact .step (lower_mark hreg e (H _ e.1) l u)
      (ih (fun _ h => H _ (h.trans e.1)) (e.1.trans l))

include hreg in
theorem lower_row (e : E n x y) {i : ℕ} (j : i < n) (v : x i < y i)
    (H : OneMark a (x i)) (l : y i < a) (u : a ≤ y n) :
    Motion (o) a (x i) (y i) :=
  lower_mark hreg (descend hreg e (JointPinsCoreHardWalls.reach_refl _)
    j (e.shape.right _ _ j le_rfl) v) H l u

include hreg in
theorem long_through_mark (D : NoCross a) (e : E n x y)
    (J : (∃ s < n, a ≤ x s) ∨ (∃ t, a ≤ t ∧ t < y n ∧ Level t))
    {i : ℕ} (j : i < n) (v : x i < y i) (l : y i < a)
    (H : ∀ r ≤ x i, OneMark a r) (k : ℕ) : Chain (o) a k (x i) := by
  classical
  have r : a < y n := by
    rcases J with ⟨s,h,g⟩|⟨t,u,w,_⟩
    · exact (g.trans (e.shape.le _ h.le)).trans_lt (e.shape.right _ _ h le_rfl)
    exact u.trans_lt w
  have m := lower_row hreg e j v (H _ le_rfl) l r.le
  induction k with
  | zero => exact .base (v.trans l)
  | succ k ih =>
    have g : Chain (o) a (k+1) (y i) := .step m ih
    obtain ⟨A,w,B,K⟩ := g.remember (m.lo.trans (v.trans l))
    let F := insert a A
    have u : A ⊆ F := Finset.subset_insert _ _
    have z : a ∈ F := Finset.mem_insert_self _ _
    obtain ⟨f,R,t⟩ := ward_cut hreg D e J (F:=F) (by
      intro b x
      rcases Finset.mem_insert.mp x with rfl|x
      · exact r
      exact (B _ x).trans_lt r)
    have T : PosCopy (x n) (x 0) F f := ⟨R.mono,R.fix,R.bound,R.keep⟩
    have Y := K _ _ _ (T.restrict u)
    rw [R.pin _ j.le (u w)] at Y
    exact lower_chain hreg Y (fun _ g => H _ g.le) (v.trans l) (t _ z le_rfl)

theorem gap_mixed (gap : S < C) (e : E n x y)
    (J : ∃ s < n, S ≤ x s) {i : ℕ} (j : i < n) (v : x i < y i)
    (l : x i < leastFailParam hreg gap) (k : ℕ) :
    Chain (o) S k (x i) := by
  have z := l.trans (leastFailParam_lt_stageOne hreg gap)
  exact long_through_mark hreg (noCross_stageOne hreg) e (.inl J) j v
    (noCross_stageOne hreg _ _ _ e _ j.le z)
    (fun _ g => oneMark_of_lt_leastFailParam hreg gap (g.trans_lt l)) k

theorem no_low_mixed (gap : S < C) (D : Short (o) S) (e : E n x y)
    (J : ∃ s < n, S ≤ x s) {i : ℕ} (j : i < n)
    (l : x i < leastFailParam hreg gap) : x i = y i := by
  obtain ⟨k,g⟩ := D _ (l.trans (leastFailParam_lt_stageOne hreg gap))
  exact (e.shape.le i j.le).eq_or_lt.resolve_right
    (fun v => g (gap_mixed hreg gap e J j v l k))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.lower_mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.long_through_mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.no_low_mixed
