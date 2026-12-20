import LogicUnity.CrossRepo.JointPinsClosureFiniteBand

/-!
# Resetting a point in a finite initial segment

For a copy fixing the preceding segment, one can restore the next
point in any supported row once the copied row admits a response
fixing that point whenever it has a suitable proper pin.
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


variable {r u : Ω} {F : Finset Ω} {f : Ω → Ω}

theorem StartReach.keep_band (T : StartReach (o) q p t)
    (A : Aligned a t c) (D : Immobile q a c)
    (w : a ⋖ r) (v : r ≤ t) (g : q < r) (B : (Set.Icc q a).Finite)
    (e : E n x y) (k : y n < c) (m : On F n x y) (H : PosCopy u r F f)
    (Q : q ∈ F) (fr : r ≤ f r) (ft : f r ≤ t)
    (J : Ready r t n (f ∘ x) (f ∘ y)) :
    E n (Function.update f r r ∘ x) (Function.update f r r ∘ y) := by
  classical
  have W := H.keep _ _ _ e m
  rcases fr.eq_or_lt with z|z
  · have h : Function.update f r r = f := by
      convert Function.update_eq_self r f using 1
      exact congrArg (Function.update f r) z
    rwa [h]
  have fix (u) (j : u ∈ F) (l : u ≤ r) : Function.update f r r u = u := by
    rcases l.eq_or_lt with eq|h
    · simp [eq]
    rw [Function.update_of_ne h.ne]; exact H.fix _ j h
  by_cases U : y n = r
  · have V (i) (j : i ≤ n) : y i ≤ r := by
      rcases j.eq_or_lt with rfl|j
      exacts [U.le,(e.shape.right _ _ j le_rfl).le.trans U.le]
    exact e.congr (fun _ j => (fix _ (m _ j).1 ((e.shape.le _ j).trans (V _ j))).symm)
      (fun _ j => (fix _ (m _ j).2 (V _ j)).symm)
  by_cases I : ∃ i < n, y i = r
  · obtain ⟨i,j,h⟩ := I
    have X := (A.rigid T.lvl w v e k j).mpr h
    have M := J.lower W j (by simpa [h] using z) (by simpa [h] using ft)
      (by simp [h,X]) (by
        intro s l
        have b := (e.shape.right _ _ l j.le).trans_eq h
        exact (H.fix _ (m _ (l.le.trans j.le)).2 b).trans_lt b)
    exact M.congr (fun _ u => update_at_unique e.shape.left j.le X u)
      (fun _ u => update_at_unique e.shape.right j.le h u)
  have Y (i) (j : i < n) : y i ≠ r := fun d => I ⟨i,j,d⟩
  have X (i) (j : i < n) : x i ≠ r :=
    fun h => Y i j ((A.rigid T.lvl w v e k j).mp h)
  by_cases X' : x n = r
  · have Y' := (X'.ge.trans (e.shape.le _ le_rfl)).lt_of_ne (Ne.symm U)
    have L := T.short hreg D w v B e k X' Y'
    have b : y n ≤ t :=
      le_of_not_gt fun d => (X'.le.trans v).not_gt (Level.above T.lvl e le_rfl d)
    have V : Reach (f q) (f (y n)) := H.keep _ _ _ (T.high.lower (g.trans Y').le b)
      (fun _ _ => ⟨Q,(m _ le_rfl).2⟩)
    rw [H.fix _ Q g] at V
    have l (i) (j : i < n) : (f ∘ y) i < q :=
      (H.fix _ (m _ j.le).2 ((L _ j).trans g)).trans_lt (L _ j)
    have pos : 0 < n := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero h
      have E' : Reach r (y 0) := e.congr
        (fun i j => by interval_cases i; exact X') (fun i j => by interval_cases i; rfl)
      exact JointPinsQFreeResetReduction.not_reach_of_covBy_lt w Y' E'
    have u' : r ≤ (f ∘ x) n := by simpa [X'] using z.le
    have M := shorten_terminal W pos V (g.le.trans u') l g.le
      (u'.trans (W.shape.le _ le_rfl)) le_rfl
    refine E.congr M (fun _ j => update_at_unique e.shape.left le_rfl X' j) ?_
    intro i j
    rcases j.eq_or_lt with rfl|j
    · simp [U]
    simp [j.ne,Y i j]
  refine W.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [X']
  · simp [X _ j]
  · simp [U]
  simp [Y _ j]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.keep_band
