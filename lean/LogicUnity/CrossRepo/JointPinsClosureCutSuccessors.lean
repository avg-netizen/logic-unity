import LogicUnity.CrossRepo.JointPinsClosureBandLaw

/-!
# Closure under every finite successor of a quiet cut

The first level at or above the cut separates two arguments.
Inside its reach, use simultaneous responses fixing the segment.
At and beyond the level, extend quietness using level barriers.
In both cases the entire conclusion is inherited at the next point.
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

theorem quiet_after_level (L : Level q) (Z : Quiet q c) (w : q ⋖ p) : Quiet p c := by
  intro n x y e j k i m l
  rcases (w.le_of_lt l).eq_or_lt with h|h
  · exact le_antisymm (e.shape.le _ m.le) (le_of_not_gt fun d =>
      h.le.not_gt (Level.above L e m.le (h.ge.trans_lt d)))
  exact Z _ _ _ e (w.le.trans j) k _ m h

theorem start_of_quiet (L : LimitOfTops q) (Z : Quiet q S) (w : q ⋖ p)
    (U : EndAt q t) (g : q < t) : o < q ∧ StartReach (o) q p t := by
  have nz : o < q := (botElem_le hreg _).lt_of_ne (by
    intro e
    exact g.not_ge (U.2.2 _ (e ▸ level_bottom hreg) le_rfl))
  have R := reach_when_quiet hreg L Z (U.age hreg nz) (U.below hreg).le
  have D := enough_levels L
  have F : (Earlier q).Finite :=
    Set.finite_empty.subset (fun _ m => (lt_irrefl q (D _ _ _ m.2 _ le_rfl m.1)).elim)
  exact ⟨nz,w,le_of_not_gt (w.2 g),U.2.1,finite_floor_test F,R,
    fun _ _ M => lt_irrefl _ (D _ _ _ M.2 1 (by decide) M.1)⟩

theorem StartReach.quiet_band (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Q : Quiet q c) (nz : o < q) (I : IterSucc m q a) (v : a ≤ t) : Quiet a c := by
  have H := (T.band hreg L Q nz I v).2
  intro n x y e j k i l z
  rcases lt_or_ge (x i) q with g|g
  · exact Q _ _ _ e ((iterSucc_le I).trans j) k _ l g
  exact H _ _ _ e k _ l g z.le

theorem cut_successors (D : NoCross q) (Z : Quiet q S) (V : FixedParam S q)
    (I : IterSucc m q a) (h : a < S) : FixedParam S a ∧ Quiet a S := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨t,U⟩ := endpoint hreg ((iterSucc_le I).trans_lt h)
  suffices goal : ∀ m a, IterSucc m q a → a < S →
      FixedParam S a ∧ Quiet a S ∧ (t ≤ a → Level a) by
    obtain ⟨H,K,_⟩ := goal _ _ I h
    exact ⟨H,K⟩
  intro k
  induction k with
  | zero =>
    intro a K _
    obtain rfl := iterSucc_zero.mp K
    exact ⟨V,Z,fun j => (le_antisymm j U.1) ▸ U.2.1⟩
  | succ k ih =>
    intro r J v
    obtain ⟨s,G,w⟩ := J
    obtain ⟨V',Z',Y⟩ := ih _ G (w.lt.trans v)
    rcases lt_or_ge s t with l|l
    · have b := (iterSucc_le G).trans_lt l
      have L : LimitOfTops q := (cut_cases hreg D).resolve_left
        (fun p => b.not_ge (U.2.2 _ p le_rfl))
      obtain ⟨p,j⟩ := exists_covBy_of_noMaxOrder q
      obtain ⟨nz,T⟩ := start_of_quiet hreg L Z j U b
      have R : r ≤ t := le_of_not_gt (w.2 l)
      have K : IterSucc (k+1) q r := ⟨s,G,w⟩
      exact ⟨T.fixed_band hreg L Z nz V K R,T.quiet_band hreg L Z nz K R,
        fun f => (le_antisymm f R) ▸ U.2.1⟩
    have B := Y l
    exact ⟨successor_quiet_level hreg B w v V' Z',quiet_after_level B Z' w,
      fun _ => successor_level hreg B w⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.cut_successors
