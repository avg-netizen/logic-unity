import LogicUnity.CrossRepo.JointPinsClosurePrefixLevel

/-!
# A single test for all terminal crossings

Only the upper endpoint needs a lower test. Inside the interval
a copied value can move either way. The induction on the high
terminal source restores every changed coordinate together.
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

theorem StartReach.keep_level (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Z : Quiet q c) (nz : o < q)
    (K : PrefixLevel q a) (g : q < a) (v : a ≤ t)
    (D : FixedBetween q a c)
    (e : E n x y) (b : y n < c) (m : On F n x y)
    (H : PosCopy u q F f) (Q : q ∈ F) (P : a ∈ F)
    (fq : f q = q) (fa : a ≤ f a) (J : AlignAbove q a t u) :
    E n (restoreThrough a f ∘ x) (restoreThrough a f ∘ y) := by
  classical
  have W := H.keep _ _ _ e m
  have V (z) (i : z ∈ F) (k : q ≤ z) (h : z ≤ t) : Reach q (f z) := by
    have r : Reach (f q) (f z) :=
      H.keep _ _ _ (T.high.lower k h) (fun _ _ => ⟨Q,i⟩)
    rwa [fq] at r
  have R (z) (i : z ∈ F) (l : q < z) (j : z ≤ a) : q < f z ∧ f z ≤ t :=
    ⟨fq.ge.trans_lt (H.mono _ Q _ i l),le_of_not_gt fun k =>
      (g.le.trans v).not_gt (Level.above T.lvl (V _ i l.le (j.trans v)) le_rfl k)⟩
  have M := restore_order H.mono P fa
  rcases le_or_gt (y n) a with l|l
  · have Y (i) (j : i ≤ n) : y i ≤ a := by
      rcases j.eq_or_lt with rfl|j
      exacts [l,(e.shape.right _ _ j le_rfl).le.trans l]
    exact e.congr (fun _ j => (show restoreThrough a f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough a f _ = _ from if_pos (Y _ j)).symm)
  rcases lt_or_ge a (x n) with k|k
  · refine restore_above J e m W (H.bound _ (m _ le_rfl).2) k
      (fa.trans_lt (H.mono _ P _ (m _ le_rfl).1 k)) M ?_ R ?_
    · intro z j s
      rcases s.eq_or_lt with h|h
      exacts [h.symm ▸ fq,H.fix _ j h]
    intro i j u
    apply D _ _ _ e k b _ j
    · exact u.elim And.left
        (fun r => T.above hreg e j r.1 (r.2.trans v))
    exact u.elim And.right (fun r => (e.shape.le _ j.le).trans r.2)
  have h : y n ≤ t :=
    le_of_not_gt fun z => (k.trans v).not_gt (Level.above T.lvl e le_rfl z)
  have B := V _ (m _ le_rfl).2 (g.trans l).le h
  have U : q ≤ x n := le_of_not_gt fun j =>
    (g.trans l).not_ge (enough_levels L _ _ _ e _ le_rfl j).le
  have X (i) (j : i < n) : x i < a := (e.shape.left _ _ j le_rfl).trans_le k
  have small : ∀ i < n, y i < q := by
    rcases U.eq_or_lt with r|r
    · intro i j
      have z := (e.shape.left _ _ j le_rfl).trans_eq r.symm
      exact (Z _ _ _ e (g.trans l).le b _ j z).symm.trans_lt z
    exact (T.short_level hreg L Z nz K v e b r k l).2
  have E' : At n x y (x n) (f (y n)) := by
    rcases U.eq_or_lt with r|r
    · exact fixed_terminal e rfl
        (fun i j => Z _ _ _ e (g.trans l).le b _ j
          ((e.shape.le _ j.le).trans_lt (small _ j))) (r ▸ B)
    have pos := (T.short_level hreg L Z nz K v e b r k l).1
    have Y := (R _ (m _ le_rfl).1 r k).1
    have Y' := (k.trans fa).trans (H.mono _ P _ (m _ le_rfl).2 l).le
    have Z' (i) (j : i < n) : (f ∘ y) i < q :=
      (H.fix _ (m _ j.le).2 (small _ j)).trans_lt (small _ j)
    have D' := shorten_terminal W pos B Y.le Z' r.le Y' le_rfl
    refine E.congr D' ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · simp
    · simp [j.ne,H.fix _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (small _ j))]
    · simp
    simp [j.ne,H.fix _ (m _ j.le).2 (small _ j)]
  refine E.congr E' ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [restoreThrough,k]
  · simp [restoreThrough,j.ne,(X _ j).le]
  · simp [restoreThrough,l.not_ge]
  simp [restoreThrough,j.ne,(small _ j).le.trans g.le]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.keep_level
