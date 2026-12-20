import LogicUnity.CrossRepo.JointPinsClosurePull

/-!
# A finite interval above a rigid input

If no movement has input q, the lower end of every movement with
input reached by q belongs to the same reach interval. Therefore a
finite initial part of this interval admits no movement before a
later proper pin, or at a roof above stage one.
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
variable {i : ℕ} {r : Ω}

def InputRigid (z q : Ω) := ∀ a b, ¬ Motion z a b q

include hreg in
theorem incoming_floor (H : InputRigid (o) q) (R : Reach q b)
    (M : Motion (o) a p b) : q ≤ p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,w⟩ := exists_covBy_of_noMaxOrder q
  exact le_of_not_gt fun h => H _ _ (pull_reach hreg M R h w)

include hreg in
theorem chain_ceiling (H : InputRigid (o) q) (R : Reach q b)
    (f : IterSucc m q b) (k : q ≤ p) (j : p ≤ b)
    (V : Chain (o) a n p) : n ≤ m := by
  induction V generalizing m b with
  | base => exact Nat.zero_le _
  | step e _ ih =>
    have B := incoming_floor hreg H (R.lower k j) e
    cases m with
    | zero =>
      have eq : q = b := f
      exact ((B.trans_lt e.1).not_ge (j.trans_eq eq.symm)).elim
    | succ m =>
      obtain ⟨u,t,w⟩ := f
      have h := w.le_of_lt (e.1.trans_le j)
      exact Nat.succ_le_succ (ih (R.lower (B.trans h) w.le) t B h)

omit [WellFoundedLT Ω] in
theorem finite_interval (f : IterSucc m q b) : Set.Finite (Set.Icc q b) := by
  induction m generalizing b with
  | zero =>
    have k : q = b := f
    rw [k,Set.Icc_self]
    exact Set.finite_singleton _
  | succ m ih =>
    obtain ⟨u,h,w⟩ := f
    refine ((ih h).insert b).subset ?_
    intro z j
    rcases j.2.eq_or_lt with rfl|v
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨j.1,w.le_of_lt v⟩

include hreg in
theorem proper_interval (H : InputRigid (o) q) (R : Reach q b)
    (f : IterSucc m q b) (e : E n x y) (j : i < s) (k : s < n) (u : x i ∈ Set.Icc q b) :
    x i = y i := by
  refine (e.shape.le _ (j.trans k).le).eq_or_lt.resolve_right ?_
  intro v
  refine infinite_outputs hreg e j k v ((finite_interval f).subset ?_)
  intro r M
  have T : Motion (o) (x s) r (x i) := M
  exact ⟨incoming_floor hreg H (R.lower u.1 u.2) T,T.1.le.trans u.2⟩

theorem high_interval (H : InputRigid (o) q) (R : Reach q b)
    (f : IterSucc m q b) (e : E n x y) (j : i < n) (g : S ≤ y n) (l : b < S)
    (u : x i ∈ Set.Icc q b) : x i = y i := by
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro v
  obtain ⟨t,K⟩ := endpoint hreg (u.2.trans_lt l)
  have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) v
  exact (Nat.lt_succ_self m).not_ge (chain_ceiling hreg H R f u.1 u.2
    (M.long hreg K ((K.below hreg).trans_le g) (m+1)))

theorem high_interval_iff (H : InputRigid (o) q) (R : Reach q b)
    (f : IterSucc m q b) (e : E n x y) (j : i < n) (g : S ≤ y n) (l : b < S)
    (u : r ∈ Set.Icc q b) : x i = r ↔ y i = r := by
  suffices K : y i ∈ Set.Icc q b → x i ∈ Set.Icc q b by
    exact ⟨fun t => (high_interval hreg H R f e j g l (t.symm ▸ u)).symm.trans t,
      fun t => (high_interval hreg H R f e j g l (K (t.symm ▸ u))).trans t⟩
  intro w
  rcases (e.shape.le _ j.le).eq_or_lt with t|t
  · exact t.symm ▸ w
  have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) t
  exact ⟨incoming_floor hreg H (R.lower w.1 w.2) M,t.le.trans w.2⟩

theorem predecessor_rigid (gap : S < C) (w : q ⋖ leastFailParam hreg gap) :
    InputRigid (o) q :=
  fun _ _ M => M.1.ne (predecessor_fixed hreg gap w M.2 (i:=1) (by decide) rfl)

theorem first_failure_rigid (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (R : Recurrent q) (e : E n x y) (j : i < n) (g : S ≤ y n) :
    x i = leastFailParam hreg gap ↔ y i = leastFailParam hreg gap :=
  high_interval_iff hreg (predecessor_rigid hreg gap w) ((next_iff w).mpr R)
    (iterSucc_one.mpr w) e j g (leastFailParam_lt_stageOne hreg gap) ⟨w.le,le_rfl⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.chain_ceiling
#print axioms LogicUnity.CrossRepo.JointPinsClosure.proper_interval
#print axioms LogicUnity.CrossRepo.JointPinsClosure.high_interval_iff
#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_failure_rigid
