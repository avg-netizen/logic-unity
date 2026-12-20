import LogicUnity.CrossRepo.JointPinsClosureSuccessorSecond
import LogicUnity.CrossRepo.JointPinsClosureStuckLimit

/-!
# Raising a liftable roof within the reach of its base

Every point between the roof and the highest reach admits the
substitution. A motion from such a point therefore also exists from
the roof, without requiring a reach starting at the roof.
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


variable {r δ : Ω}
open JointPinsFiniteGapRigidity

theorem LiftableRoof.terminal (D : LiftableRoof a b)
    (R : Reach a r) (v : b ≤ r) : TerminalLift b r := by
  classical
  intro n x y e l
  let f := Function.update id b r
  have Z : f b = r := Function.update_self ..
  have X (i) (h : i < n) : f (x i) = x i :=
    Function.update_of_ne ((e.shape.le _ h.le).trans_lt
      ((e.shape.right _ _ h le_rfl).trans_le l)).ne _ _
  have Y (i) (h : i < n) : f (y i) = y i :=
    Function.update_of_ne ((e.shape.right _ _ h le_rfl).trans_le l).ne _ _
  rcases l.eq_or_lt with k|k
  case inr =>
    refine e.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    exacts [(Function.update_of_ne ((e.shape.le _ le_rfl).trans_lt k).ne r id).symm,
      (X _ j).symm,(Function.update_of_ne k.ne r id).symm,(Y _ j).symm]
  have W := (e.shape.le _ le_rfl).trans_eq k
  have O := image_shape e.shape
    (OrderOn.top (F:=rowSupport n x y) (f:=id) (fun _ _ _ _ h => h)
      (by
        intro z m
        rcases Finset.mem_union.mp m with m|m <;>
          obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp m
        · have g := Nat.le_of_lt_succ (Finset.mem_range.mp j)
          exact (e.shape.le _ g).trans (g.eq_or_lt.elim
            (fun t => ((congrArg y t).trans k).le) (fun t => ((e.shape.right _ _ t le_rfl).trans_eq k).le))
        have g := Nat.le_of_lt_succ (Finset.mem_range.mp j)
        exact g.eq_or_lt.elim (fun t => ((congrArg y t).trans k).le)
          (fun t => ((e.shape.right _ _ t le_rfl).trans_eq k).le)) v)
    (fun _ h => ⟨mem_rowSupport_left h,mem_rowSupport_right h⟩)
  by_cases J : ∃ i < n, a ≤ y i
  · obtain ⟨i,j,g⟩ := J
    have V := D.proper _ _ _ e k i j g
    exact (E.refl O.left).congr (fun _ _ => rfl) (fun _ h => congrArg f (V _ h))
  push Not at J
  have A := (congrArg f k).trans Z
  have B : At n x y (f (x n)) r := by
    rcases lt_or_ge (x n) a with h|h
    · have K := e.weaken le_rfl h.le (D.lt.le.trans_eq k.symm) J (.inr rfl)
      have U := K.lift (show Reach (Function.update y n a n) r from by simpa using R)
      rw [show f (x n) = x n from Function.update_of_ne (h.trans D.lt).ne _ _]
      simpa only [At,Function.update_idem] using U
    rcases Nat.eq_zero_or_pos n with rfl|j
    · have C' : Reach (f (x 0)) r := by
        rcases W.eq_or_lt with u|u
        · rw [u,Z]
          exact JointPinsCoreHardWalls.reach_refl _
        rw [show f (x 0) = x 0 from Function.update_of_ne u.ne _ _]
        rcases h.eq_or_lt with t|t
        · rwa [←t]
        have V : Reach (x 0) (y 0) :=
          e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
        exact (D.zero _ t u (k ▸ V)).elim
      exact C'.congr (by intro i l; interval_cases i; simp) (by intro i l; interval_cases i; simp)
    let F := (Finset.range n).image x ∪ (Finset.range n).image y
    have I (i) (j : i < n) : x i ∈ F ∧ y i ∈ F :=
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr j)),
       Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr j))⟩
    have L (z) (m : z ∈ F) : z < a := by
      rcases Finset.mem_union.mp m with m|m <;> obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp m
      · exact (e.shape.le _ (Finset.mem_range.mp j).le).trans_lt (J _ (Finset.mem_range.mp j))
      exact J _ (Finset.mem_range.mp j)
    have G : a ≤ f (x n) := W.eq_or_lt.elim (fun u =>
      (D.lt.le.trans v).trans_eq ((congrArg f u).trans Z).symm)
      (fun u => h.trans_eq (show f (x n) = x n from Function.update_of_ne u.ne _ _).symm)
    have H : f (x n) ≤ r := (O.le _ le_rfl).trans_eq A
    exact (interval_type R L G H le_rfl n x y j I).mpr
      (terminal_at e (show Reach a (y n) from k.symm ▸ R.lower D.lt.le v) j h I L)
  refine E.congr B ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  exacts [Function.update_self ..,(Function.update_of_ne j.ne _ _).trans (X _ j).symm,
    (Function.update_self ..).trans A.symm,(Function.update_of_ne j.ne _ _).trans (Y _ j).symm]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LiftableRoof.terminal
