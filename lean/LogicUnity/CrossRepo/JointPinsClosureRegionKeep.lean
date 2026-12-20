import LogicUnity.CrossRepo.JointPinsClosureCrossing

/-!
# Restoration inside a relative interval

For a terminal crossing, the interval hypothesis already supplies
the restored row. This allows the same simultaneous restoration
at every relative level without a global barrier there.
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


variable {F : Finset Ω} {f : Ω → Ω} {u : Ω}

theorem Region.keep (T : Region q t c) {A : Finset Ω} (E' : Exterior q t c A) (S' : A ⊆ F)
    (K : PrefixLevel q a) (g : q < a) (v : a ≤ t) (D : FixedBetween q a c)
    (e : E n x y) (b : y n < c) (m : On F n x y)
    (H : PosCopy u q F f) (Q : q ∈ F) (P : a ∈ F)
    (fq : f q = q) (fa : a ≤ f a) (J : AlignAbove q a t u) :
    E n (restoreThrough a f ∘ x) (restoreThrough a f ∘ y) := by
  classical
  have W := H.keep _ _ _ e m
  have R (z) (i : z ∈ F) (l : q < z) (j : z ≤ a) : q < f z ∧ f z ≤ t :=
    ⟨fq.ge.trans_lt (H.mono _ Q _ i l),T.top.2 (T.map_reach H Q fq i l.le (j.trans v))⟩
  have M := restore_order H.mono P fa
  have Z (z) (j : z ∈ F) (s : z ≤ q) : f z = z := by
    rcases s.eq_or_lt with h|h
    exacts [h.symm ▸ fq,H.fix _ j h]
  rcases le_or_gt (y n) a with l|l
  · have Y (i) (j : i ≤ n) : y i ≤ a := by
      rcases j.eq_or_lt with rfl|j
      exacts [l,(e.shape.right _ _ j le_rfl).le.trans l]
    exact e.congr (fun _ j => (show restoreThrough a f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough a f _ = _ from if_pos (Y _ j)).symm)
  rcases lt_or_ge a (x n) with k|k
  · refine restore_above J e m W (H.bound _ (m _ le_rfl).2) k
      (fa.trans_lt (H.mono _ P _ (m _ le_rfl).1 k)) M Z R ?_
    intro i j u
    apply D _ _ _ e k b _ j
    · exact u.elim And.left (fun r => T.over e b j r.1 (r.2.trans v))
    exact u.elim And.right (fun r => (e.shape.le _ j.le).trans r.2)
  rcases lt_or_ge q (x n) with j|j
  · obtain ⟨_,Y,B⟩ := T.cross E' K v e b j k l
    have N := B _ _ _ S' m H Q fq ((k.trans fa).trans (H.mono _ P _ (m _ le_rfl).2 l).le)
    refine E.congr N ?_ ?_ <;> intro i u <;> rcases u.eq_or_lt with rfl|u
    · simp [restoreThrough,k]
    · simp [restoreThrough,u.ne,(e.shape.le _ u.le).trans ((Y _ u).le.trans g.le)]
    · simp [restoreThrough,l.not_ge]
    simp [restoreThrough,u.ne,(Y _ u).le.trans g.le]
  have X (i) (u : i ≤ n) : x i ≤ q := by
    rcases u.eq_or_lt with rfl|u
    exacts [j,(e.shape.left _ _ u le_rfl).le.trans j]
  refine W.congr ?_ ?_
  · intro i u
    exact (Z _ (m _ u).1 (X _ u)).trans
      (show restoreThrough a f (x i) = x i from if_pos ((X _ u).trans g.le)).symm
  intro i u
  by_cases w : y i ≤ a
  · have j' := u.lt_of_ne fun h => l.not_ge (h ▸ w)
    have r : y i ≤ q := le_of_not_gt fun h => (X _ u).not_gt (T.over e b j' h (w.trans v))
    exact (Z _ (m _ u).2 r).trans (show restoreThrough a f (y i) = y i from if_pos w).symm
  exact (show restoreThrough a f (y i) = f (y i) from if_neg w).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.keep
