import LogicUnity.CrossRepo.JointPinsClosureRootBlock

/-!
# Exterior follows from fixation at a greatest reach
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


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

include hreg in
theorem max_level (nz : o < j) (R : IsGreatest {z | Reach j z} l) : PrefixLevel j l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have B : Reach j l := R.1
  rcases (reach_le B).eq_or_lt with rfl|g
  · exact PrefixLevel.base _
  obtain ⟨r,H⟩ := exists_covBy_of_noMaxOrder l
  refine (prefix_level_iff g H).mpr (fun A => H.lt.not_ge (R.2 ?_))
  refine reach_of_ages hreg nz (g.trans H.lt).le ?_
  intro z h
  have T : Age z l r := E_lower_param h.le A
  exact E.comp (B.param h) T

include hreg in
theorem prefix_terminal (e : E n x y) (N : 0 < n)
    (Y : ∀ i < n, y i < j) (g : j < x n) (L : Reach j k)
    (V : At n x y k l) (s : x n ≤ l) : At n x y (x n) l := by
  rcases le_or_gt k (x n) with b|b
  · exact V.weaken N b s le_rfl (fun _ i => (Y _ i).trans (g.trans_le s))
  let z := x (n-1)
  have i : n-1 < n := by omega
  have p : z < j := (e.shape.le _ i.le).trans_lt (Y _ i)
  have H : Age z (x n) k := age_part hreg (L.param p) g.le b.le le_rfl
  have Q : Prefix n x z := by
    refine ⟨fun _ _ a b => e.shape.left _ _ a b.le,?_⟩
    intro s h
    rcases (show s ≤ n-1 by omega).eq_or_lt with rfl|w
    · exact le_rfl
    exact (e.shape.left _ _ w i.le).le
  exact (H.fixed N Q).comp V

include hreg in
theorem exterior_of_fix (nz : o < j) (R : IsGreatest {z | Reach j z} l)
    (e : E n x y) (G : j < x n) (K : x n ≤ l) (H : l < y n)
    (T : ∀ i < n, j ≤ y i → FixThrough j n x y) : Outside j ∅ n x y := by
  classical
  have P := max_level hreg nz R
  have N : 0 < n := by
    by_contra! s
    obtain rfl := Nat.eq_zero_of_le_zero s
    have W : Reach (x 0) (y 0) :=
      e.congr (by intro i k; interval_cases i; rfl) (by intro i k; interval_cases i; rfl)
    exact H.not_ge (P.blocks (W.param G) K)
  have Y (i) (s : i < n) : y i < j := lt_of_not_ge fun v =>
    H.not_ge (P.blocks ((T _ s v).age e G) K)
  refine ⟨N,Y,?_⟩
  intro F a f _ m B I E' h
  have L : Reach (f j) (f (x n)) := B.keep _ _ _
    (Reach.lower R.1 G.le K) (fun _ _ => ⟨I,(m _ le_rfl).1⟩)
  rw [E'] at L
  refine prefix_terminal hreg e N Y G L ?_ h
  refine (B.keep _ _ _ e m).congr ?_ ?_ <;> intro i s <;> rcases s.eq_or_lt with rfl|s
  · simp
  · simp [s.ne,B.fix _ (m _ s.le).1 ((e.shape.le _ s.le).trans_lt (Y _ s))]
  · simp
  simp [s.ne,B.fix _ (m _ s.le).2 (Y _ s)]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.max_level
#print axioms LogicUnity.CrossRepo.JointPinsClosure.prefix_terminal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.exterior_of_fix
