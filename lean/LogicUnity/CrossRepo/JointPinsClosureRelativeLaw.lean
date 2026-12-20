import LogicUnity.CrossRepo.JointPinsClosureAlignAbove

/-!
# Closure at a blocked relative level

Only the upper endpoint needs a lower test when proper positions
inside the interval are immobile at higher source roofs. A sufficient
condition is that lower bounds for every coordinate are testable
through the common endpoint.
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


theorem StartReach.fixed_level (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (K : PrefixLevel q a) (g : q < a) (v : a ≤ t)
    (D : ∀ c, FixedBetween q a c) : FixedParam S a := by
  classical
  have l : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  have qt := T.next.lt.trans_le T.end_le
  have sa := v.trans_lt l
  intro b u
  have E' := reach_pin hreg V u (qt.trans l)
    (qt.trans_eq (T.max_end hreg).symm)
  rw [T.max_end hreg] at E'
  obtain ⟨c,h⟩ := hreg.noMaxOrder.exists_gt b
  have Z := no_cross_quiet hreg (enough_levels L) (qt.trans l) V Q c
  have A := T.align_above hreg L Z nz K g v (D c)
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact sa
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact sa.trans_le u
  · intro i j
    interval_cases i
    exacts [le_rfl,u]
  intro F low
  obtain ⟨f,H,B⟩ := A _ _ _ E' sa h 1 (by decide) qt le_rfl F low
  refine ⟨f,H.mono,fun _ m h => B _ m (show _ < a from h).le,?_,H.bound,H.keep⟩
  intro i j d
  interval_cases i
  · exact B _ d le_rfl
  exact (lt_irrefl b (low _ d)).elim

theorem StartReach.fixed_tested (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (G : ∀ z, q < z → z ≤ a → LowerTest q z a) (g : q < a) (v : a ≤ t) :
    FixedParam S a := by
  have l : t < S := by
    obtain ⟨_,_,J⟩ := T.lvl
    exact leastTop_lt_stageOne hreg J
  refine T.fixed_level hreg L Q nz V ((G _ g le_rfl).to_level g.le) g v ?_
  intro c
  have Z := no_cross_quiet hreg (enough_levels L)
    ((g.trans_le v).trans l) V Q c
  exact T.tested_between hreg (T.aligned hreg L Z nz) v G

theorem StartReach.fixed_by_one_test (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (w : a ⋖ b) (g : q < a) (v : a ≤ t)
    (N : ¬ Age q a b) (D : ∀ c, FixedBetween q a c) :
    FixedParam S a :=
  T.fixed_level hreg L Q nz V ((prefix_level_iff g w).mpr N) g v D

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.fixed_level
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.fixed_tested
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.fixed_by_one_test
